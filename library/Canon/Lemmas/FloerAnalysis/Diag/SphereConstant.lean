/-
Holomorphic spheres in a symmetric product through a divisor in general position are constant.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Canon.Lemmas.SymmetricProduct.Topology
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Holomorphic spheres through a divisor in general position

A holomorphic one-form on a Riemann surface `S` is given here by local primitives: for each
point `x` a function `h x`, holomorphic near `x`, with any two of them differing by a constant
near every point where both are primitives.  The sum of the values of a primitive over the
points of a divisor is holomorphic in the divisor, so a holomorphic sphere in `Sym^d(S)` pulls
every one-form back to a holomorphic one-form of the Riemann sphere, which is zero.  If `d` one
forms have a non-zero determinant at the points of a divisor, the sums of their primitives are
coordinates near this divisor, so the spheres through it are constant.

## Main results

* `FloerAnalysis.Diag.differentiableAt_pointSum_comp`: sums over the points of a moving divisor
  of a holomorphic function are holomorphic.
* `FloerAnalysis.Diag.eq_apply_zero_of_det_ne_zero`: a sphere through a divisor at which the
  forms have non-zero determinant is constant.
-/

open Filter Set Topology SymmetricProductSpace

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The sum of the values of `H` at the points of an unordered tuple. -/
def pointSum (H : S → ℂ) (s : SymmetricProductSpace S d) : ℂ :=
  ((points s).map H).sum

/-- The sum over the points of the image of a tuple is the sum over its entries. -/
theorem pointSum_mk (H : S → ℂ) (p : Fin d → S) : pointSum H (mk p) = ∑ k, H (p k) := by
  rw [pointSum, points_mk, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

section

variable [ChartedSpace ℂ S]

/-- The functions `h x` are local primitives of one holomorphic one-form: near every point `x`
the function `h x` is holomorphic and differs from `h y` by a constant near every such `y`. -/
def IsPrimitiveSystem (h : S → S → ℂ) : Prop :=
  ∀ x, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h x) y ∧ ∃ c, ∀ᶠ z in 𝓝 y, h y z = h x z + c

/-- The function `H` is a primitive near `x` of the form with the primitives `h`. -/
def IsAdaptedAt (h : S → S → ℂ) (H : S → ℂ) (x : S) : Prop :=
  ∃ c, ∀ᶠ z in 𝓝 x, H z = h x z + c

/-- A primitive near `x` is a holomorphic primitive near every point close to `x`. -/
theorem IsAdaptedAt.eventually {h : S → S → ℂ} (hh : IsPrimitiveSystem h) {H : S → ℂ} {x : S}
    (hH : IsAdaptedAt h H x) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y ∧ IsAdaptedAt h H y := by
  obtain ⟨c, hc⟩ := hH
  filter_upwards [eventually_eventually_nhds.2 hc, hh x] with y hy ⟨hd, c', hc'⟩
  refine ⟨(hd.add mdifferentiableAt_const).congr_of_eventuallyEq (f := fun z => h x z + c) hy,
    c - c', ?_⟩
  filter_upwards [hy, hc'] with z hz hz'
  rw [hz, hz']
  ring

omit [ChartedSpace ℂ S] in
/-- Finitely many points have one function that is a primitive near each of them. -/
theorem exists_isAdaptedAt [T2Space S] (h : S → S → ℂ) {F : Set S} (hF : F.Finite) :
    ∃ H : S → ℂ, ∀ x ∈ F, IsAdaptedAt h H x := by
  classical
  obtain ⟨V, hV, hdisj⟩ := hF.t2_separation
  refine ⟨fun y => if hy : ∃ x ∈ F, y ∈ V x then h hy.choose y else 0, fun x hx => ⟨0, ?_⟩⟩
  filter_upwards [(hV x).2.mem_nhds (hV x).1] with y hy
  have hex : ∃ x ∈ F, y ∈ V x := ⟨x, hx, hy⟩
  have he : hex.choose = x := by
    by_contra hne
    exact (hdisj hex.choose_spec.1 hx hne).ne_of_mem hex.choose_spec.2 hy rfl
  simp [dif_pos hex, he]

omit [ChartedSpace ℂ S] in
/-- Two primitives near the points of a divisor have point sums that differ by a constant near
this divisor. -/
theorem exists_pointSum_eq_add {h : S → S → ℂ} {H H' : S → ℂ} {s : SymmetricProductSpace S d}
    (hH : ∀ x ∈ points s, IsAdaptedAt h H x) (hH' : ∀ x ∈ points s, IsAdaptedAt h H' x) :
    ∃ c, ∀ᶠ s' in 𝓝 s, pointSum H s' = pointSum H' s' + c := by
  obtain ⟨p, rfl⟩ := mk_surjective s
  have hk : ∀ k, ∃ c, ∀ᶠ y in 𝓝 (p k), H y = H' y + c := fun k => by
    obtain ⟨c, hc⟩ := hH (p k) (mem_points_mk.2 ⟨k, rfl⟩)
    obtain ⟨c', hc'⟩ := hH' (p k) (mem_points_mk.2 ⟨k, rfl⟩)
    refine ⟨c - c', ?_⟩
    filter_upwards [hc, hc'] with y hy hy'
    rw [hy, hy']
    ring
  choose c hc using hk
  have hev : ∀ᶠ p' in 𝓝 p, ∀ k, H (p' k) = H' (p' k) + c k :=
    eventually_all.2 fun k => ((continuous_apply k).tendsto p).eventually (hc k)
  refine ⟨∑ k, c k, ?_⟩
  filter_upwards [isOpenMap_mk.image_mem_nhds hev]
  rintro _ ⟨p', hp', rfl⟩
  rw [pointSum_mk, pointSum_mk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => hp' k

variable [RiemannSurface S] [Nonempty S]

/-- The sum over the points of a moving divisor of a function holomorphic near these points is
holomorphic. -/
theorem differentiableAt_pointSum_comp {u : ℂ → SymmetricProductSpace S d} {z : ℂ}
    (hu : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u z) {H : S → ℂ}
    (hH : ∀ x ∈ points (u z), ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y) :
    DifferentiableAt ℂ (fun z' => pointSum H (u z')) z := by
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (u z))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (u z)) with hφdef
  obtain ⟨hcont, hdiff⟩ := (mdifferentiableAt_iff _ _).1 hu
  have he : DifferentiableAt ℂ (fun z' => coefficients φ (u z')) z := by
    have : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) z u = fun z' => coefficients φ (u z') := by
      funext z'
      rfl
    rw [this] at hdiff
    simpa [differentiableWithinAt_univ, chartAt_self_eq] using hdiff
  obtain ⟨W, hW, hWo, hWp⟩ : ∃ W : Set S, (∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y) ∧
      IsOpen W ∧ ∀ x ∈ points (u z), x ∈ W :=
    ⟨interior {y | MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y},
      fun y hy => interior_subset hy, isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2 (hH x hx)⟩
  set Ω := φ.target ∩ φ.symm ⁻¹' W with hΩdef
  have hΩ : IsOpen Ω := φ.isOpen_inter_preimage_symm hWo
  have hg : DifferentiableOn ℂ (H ∘ φ.symm) Ω := fun w hw => by
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm w :=
      (contMDiffAt_symm_of_mem_maximalAtlas hφ hw.1).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_iff_differentiableAt.1
      ((hW _ hw.2).comp w h2)).differentiableWithinAt
  have hroots : ∀ w ∈ (monicPolynomial (coefficients φ (u z))).roots, w ∈ Ω := fun w hw => by
    rw [roots_monicPolynomial_coefficients] at hw
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hw
    exact ⟨φ.map_source (hsrc x hx), by simpa [φ.left_inv (hsrc x hx)] using hWp x hx⟩
  refine DifferentiableAt.congr_of_eventuallyEq
    (DifferentiableAt.comp (f := fun z' => coefficients φ (u z')) z
      (analyticAt_sum_roots hΩ hg hroots).differentiableAt he) ?_
  filter_upwards [hcont.eventually ((isOpen_setOf_forall_mem φ.open_source).mem_nhds hsrc)]
    with z' hz'
  rw [Function.comp_apply, roots_monicPolynomial_coefficients, Multiset.map_map]
  exact congrArg Multiset.sum
    (Multiset.map_congr rfl fun x hx => by simp [φ.left_inv (hz' x hx)])

omit [RiemannSurface S] [Nonempty S] in
/-- A primitive near the points of the divisor `u z` is a holomorphic primitive near the points of
the nearby divisors of the family. -/
theorem eventually_isAdaptedAt {h : S → S → ℂ} (hh : IsPrimitiveSystem h)
    {u : ℂ → SymmetricProductSpace S d} {z : ℂ} (hu : ContinuousAt u z) {H : S → ℂ}
    (hH : ∀ x ∈ points (u z), IsAdaptedAt h H x) :
    ∀ᶠ z' in 𝓝 z, ∀ x ∈ points (u z'),
      IsAdaptedAt h H x ∧ ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y := by
  have hW := isOpen_interior (s := {y | MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y ∧ IsAdaptedAt h H y})
  filter_upwards [hu.eventually ((isOpen_setOf_forall_mem hW).mem_nhds
    fun x hx => mem_interior_iff_mem_nhds.2 ((hH x hx).eventually hh))] with z' hz' x hx
  exact ⟨(interior_subset (hz' x hx)).2,
    (mem_interior_iff_mem_nhds.1 (hz' x hx) |> Filter.Eventually.mono) fun _ hy => hy.1⟩

/-- The pullback to the parameter of a family of divisors of the one-form with the primitives
`h`: the derivative of the point sum of any primitive. -/
def traceDeriv (h : S → S → ℂ) (u : ℂ → SymmetricProductSpace S d) (z : ℂ) : ℂ :=
  deriv (fun z' => pointSum
    (exists_isAdaptedAt h (Multiset.finite_toSet (points (u z)))).choose (u z')) z

omit [Nonempty S] in
/-- Any primitive computes the pulled back form. -/
theorem deriv_pointSum_comp {h : S → S → ℂ} {u : ℂ → SymmetricProductSpace S d} {z : ℂ}
    (hu : ContinuousAt u z) {H : S → ℂ} (hH : ∀ x ∈ points (u z), IsAdaptedAt h H x) :
    deriv (fun z' => pointSum H (u z')) z = traceDeriv h u z := by
  obtain ⟨c, hc⟩ := exists_pointSum_eq_add hH
    (exists_isAdaptedAt h (Multiset.finite_toSet (points (u z)))).choose_spec
  rw [Filter.EventuallyEq.deriv_eq (f₁ := fun z' => pointSum H (u z')) (hu.eventually hc),
    deriv_add_const, traceDeriv]

/-- The pulled back form is holomorphic. -/
theorem analyticAt_traceDeriv {h : S → S → ℂ} (hh : IsPrimitiveSystem h)
    {u : ℂ → SymmetricProductSpace S d} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u) (z : ℂ) :
    AnalyticAt ℂ (traceDeriv h u) z := by
  obtain ⟨H, hH⟩ := exists_isAdaptedAt h (Multiset.finite_toSet (points (u z)))
  have hev := eventually_isAdaptedAt hh (hu z).continuousAt hH
  have hd : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ (fun z' => pointSum H (u z')) z' :=
    hev.mono fun z' hz' => differentiableAt_pointSum_comp (hu z') fun x hx => (hz' x hx).2
  refine (Complex.analyticAt_iff_eventually_differentiableAt.2 hd).deriv.congr ?_
  exact hev.mono fun z' hz' => deriv_pointSum_comp (hu z').continuousAt fun x hx => (hz' x hx).1

/-- A holomorphic sphere pulls every holomorphic one-form back to zero. -/
theorem traceDeriv_eq_zero {h : S → S → ℂ} (hh : IsPrimitiveSystem h)
    {u v : ℂ → SymmetricProductSpace S d} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) (z : ℂ) :
    traceDeriv h u z = 0 := by
  have hne : ∀ z : ℂ, z ≠ 0 → traceDeriv h u z = traceDeriv h v z⁻¹ * -(z ^ 2)⁻¹ := by
    intro z hz
    obtain ⟨H, hH⟩ := exists_isAdaptedAt h (Multiset.finite_toSet (points (u z)))
    have hH' : ∀ x ∈ points (v z⁻¹), IsAdaptedAt h H x := fun x hx => hH x (by rwa [huv z hz])
    have hdv : DifferentiableAt ℂ (fun z' => pointSum H (v z')) z⁻¹ :=
      differentiableAt_pointSum_comp (hv _) fun x hx =>
        ((eventually_isAdaptedAt hh (hv _).continuousAt hH').self_of_nhds x hx).2
    have he : (fun z' => pointSum H (u z')) =ᶠ[𝓝 z] fun z' => pointSum H (v z'⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with z' hz'
      rw [huv z' hz']
    rw [← deriv_pointSum_comp (hu z).continuousAt hH, he.deriv_eq,
      ← deriv_pointSum_comp (hv _).continuousAt hH']
    exact (hdv.hasDerivAt.comp z (hasDerivAt_inv hz)).deriv
  refine Differentiable.apply_eq_of_tendsto_cocompact
    (fun z => (analyticAt_traceDeriv hh hu z).differentiableAt) z ?_
  rw [← Metric.cobounded_eq_cocompact]
  have h1 : Tendsto (fun z : ℂ => traceDeriv h v z⁻¹) (Bornology.cobounded ℂ)
      (𝓝 (traceDeriv h v 0)) :=
    (analyticAt_traceDeriv hh hv 0).continuousAt.tendsto.comp tendsto_inv₀_cobounded
  have h2 : Tendsto (fun z : ℂ => -(z ^ 2)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [inv_pow] using ((tendsto_inv₀_cobounded (α := ℂ)).pow 2).neg
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [Bornology.isBounded_singleton (x := (0 : ℂ))] with z hz
  exact (hne z hz).symm

/-- If the forms with the primitives `h i` have a non-zero determinant at the points `p k`, then
the sphere `u` with `u 0` the divisor of the `p k` is constant near `0`. -/
theorem eventually_eq_apply_zero {h : Fin d → S → S → ℂ} (hh : ∀ i, IsPrimitiveSystem (h i))
    {p : Fin d → S}
    (hdet : (Matrix.of fun i k => deriv (h i (p k) ∘ (chartAt ℂ (p k)).symm)
      (chartAt ℂ (p k) (p k))).det ≠ 0)
    {u : ℂ → SymmetricProductSpace S d} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hzero : ∀ i z, traceDeriv (h i) u z = 0) (h0 : u 0 = mk p) :
    ∀ᶠ z in 𝓝 0, u z = u 0 := by
  choose H hH using fun i => exists_isAdaptedAt (h i) (Multiset.finite_toSet (points (mk p)))
  set a : Fin d → ℂ := fun k => chartAt ℂ (p k) (p k) with ha
  set A : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i k => deriv (h i (p k) ∘ (chartAt ℂ (p k)).symm) (a k) with hA
  set Φ : (Fin d → ℂ) → Fin d → ℂ := fun w i => ∑ k, H i ((chartAt ℂ (p k)).symm (w k)) with hΦ
  -- the coordinates have the matrix `A` as derivative
  have hderiv : ∀ i k, HasStrictDerivAt (H i ∘ (chartAt ℂ (p k)).symm) (A i k) (a k) := by
    intro i k
    have hmem := mem_chart_source ℂ (p k)
    have hsymm : (chartAt ℂ (p k)).symm (a k) = p k := (chartAt ℂ (p k)).left_inv hmem
    have hpk : p k ∈ points (mk p) := mem_points_mk.2 ⟨k, rfl⟩
    have hct : ContinuousAt (chartAt ℂ (p k)).symm (a k) :=
      (chartAt ℂ (p k)).continuousAt_symm ((chartAt ℂ (p k)).map_source hmem)
    have hd : ∀ᶠ w in 𝓝 (a k), DifferentiableAt ℂ (H i ∘ (chartAt ℂ (p k)).symm) w := by
      have hev := (hH i (p k) hpk).eventually (hh i)
      rw [← hsymm] at hev
      filter_upwards [hct.eventually hev, (chartAt ℂ (p k)).open_target.mem_nhds
        ((chartAt ℂ (p k)).map_source hmem)] with w hw hwt
      exact mdifferentiableAt_iff_differentiableAt.1 (hw.1.comp w
        ((contMDiffAt_symm_of_mem_maximalAtlas (n := ω)
          (IsManifold.chart_mem_maximalAtlas (p k)) hwt).mdifferentiableAt (by simp)))
    obtain ⟨c, hc⟩ := hH i (p k) hpk
    rw [← hsymm] at hc
    have he : deriv (H i ∘ (chartAt ℂ (p k)).symm) (a k) = A i k := by
      rw [Filter.EventuallyEq.deriv_eq (f₁ := H i ∘ (chartAt ℂ (p k)).symm) (hct.eventually hc),
        deriv_add_const, hsymm]
      rfl
    exact he ▸ (Complex.analyticAt_iff_eventually_differentiableAt.2 hd).hasStrictDerivAt
  let L : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo A.mulVecLin
      (Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)))).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt Φ (L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) a := by
    refine hasStrictFDerivAt_pi'' fun i => ?_
    have hs : HasStrictFDerivAt (fun w : Fin d → ℂ => ∑ k, H i ((chartAt ℂ (p k)).symm (w k)))
        (∑ k, A i k • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k)) a :=
      HasStrictFDerivAt.fun_sum fun k _ =>
        (hderiv i k).comp_hasStrictFDerivAt (f := fun w : Fin d → ℂ => w k) a
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).hasStrictFDerivAt
    refine hs.congr_fderiv ?_
    ext w
    change _ = A.mulVec w i
    simp [Matrix.mulVec, dotProduct]
  -- the coordinates of the sphere are constant
  have hu0 : ∀ i, ∀ x ∈ points (u 0), IsAdaptedAt (h i) (H i) x := fun i x hx =>
    hH i x (by rwa [h0] at hx)
  have hG : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, pointSum (H i) (u z) = pointSum (H i) (u 0) := by
    refine eventually_all.2 fun i => ?_
    have hev := eventually_isAdaptedAt (hh i) (hu 0).continuousAt (hu0 i)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    filter_upwards [Metric.ball_mem_nhds 0 hε] with z hz
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 ε).isPreconnected
      (fun z' hz' => (differentiableAt_pointSum_comp (hu z')
        fun x hx => (hball z' hz' x hx).2).differentiableWithinAt)
      (fun z' hz' => (deriv_pointSum_comp (hu z').continuousAt
        fun x hx => (hball z' hz' x hx).1).trans (hzero i z'))
      hz (Metric.mem_ball_self hε)
  -- tuples near `p` with the same coordinates are `p`
  have hN : ∀ᶠ p' in 𝓝 p, (∀ i, ∑ k, H i (p' k) = ∑ k, H i (p k)) → p' = p := by
    set c : (Fin d → S) → Fin d → ℂ := fun p' k => chartAt ℂ (p k) (p' k) with hc
    have hcc : ContinuousAt c p := continuousAt_pi.2 fun k =>
      ((chartAt ℂ (p k)).continuousAt (mem_chart_source ℂ (p k))).comp
        (f := fun p' : Fin d → S => p' k) (continuous_apply k).continuousAt
    have hsrc : ∀ᶠ p' in 𝓝 p, ∀ k, p' k ∈ (chartAt ℂ (p k)).source :=
      eventually_all.2 fun k => ((continuous_apply k).tendsto p).eventually
        ((chartAt ℂ (p k)).open_source.mem_nhds (mem_chart_source ℂ (p k)))
    filter_upwards [hsrc, hcc.eventually hstrict.eventually_left_inverse] with p' hs hinv heq
    have hval : Φ (c p') = Φ (c p) := funext fun i => by
      simpa [hΦ, hc, fun k => (chartAt ℂ (p k)).left_inv (hs k),
        fun k => (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))] using heq i
    have hcp : c p' = c p := by
      rw [← hinv, hval]
      exact hstrict.eventually_left_inverse.self_of_nhds
    exact funext fun k => (chartAt ℂ (p k)).injOn (hs k) (mem_chart_source ℂ (p k))
      (congrFun hcp k)
  have himg := (hu 0).continuousAt.preimage_mem_nhds (h0 ▸ isOpenMap_mk.image_mem_nhds hN)
  filter_upwards [hG, himg] with z hz hz'
  obtain ⟨p', hp', he⟩ := hz'
  rw [← he, h0, hp' fun i => ?_]
  have hi := hz i
  rwa [← he, h0, pointSum_mk, pointSum_mk] at hi

/-- A family of divisors that is constant near one parameter is constant. -/
theorem eq_of_eventually_eq {u : ℂ → SymmetricProductSpace S d}
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u) {z₀ : ℂ} (h : ∀ᶠ z in 𝓝 z₀, u z = u z₀)
    (z : ℂ) : u z = u z₀ := by
  set E := {z : ℂ | ∀ᶠ z' in 𝓝 z, u z' = u z₀}
  suffices E = univ from (this.symm.subset (mem_univ z) : z ∈ E).self_of_nhds
  have : T2Space (SymmetricProductSpace S d) := by infer_instance
  refine IsClopen.eq_univ ⟨⟨?_⟩, isOpen_setOfPred_eventually_nhds⟩ ⟨z₀, h⟩
  refine isOpen_compl_iff.2 (isClosed_iff_frequently.2 fun z₁ hz₁ => ?_)
  have hz₁0 : u z₁ = u z₀ := tendsto_nhds_unique_of_frequently_eq (hu z₁).continuousAt
    tendsto_const_nhds (hz₁.mono fun z hz => hz.self_of_nhds)
  set e := chartAt (Fin d → ℂ) (u z₁)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hu z₁).continuousAt.eventually (e.open_source.mem_nhds (mem_chart_source _ (u z₁))))
  have he : DifferentiableOn ℂ (e ∘ u) (Metric.ball z₁ ε) := fun z hz =>
    (mdifferentiableAt_iff_differentiableAt.1 (((contMDiffAt_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas (u z₁)) (hball z hz)).mdifferentiableAt (by simp)).comp z
        (hu z))).differentiableWithinAt
  obtain ⟨z₂, hz₂, hz₂'⟩ := (hz₁.and_eventually (Metric.ball_mem_nhds z₁ hε)).exists
  have heq : EqOn (e ∘ u) (fun _ => e (u z₀)) (Metric.ball z₁ ε) :=
    (he.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball z₁ ε).isPreconnected hz₂'
      (hz₂.mono fun z hz => by simp [hz])
  filter_upwards [Metric.ball_mem_nhds z₁ hε] with z hz
  exact e.injOn (hball z hz) (hz₁0 ▸ mem_chart_source _ (u z₁)) (heq hz)

/-- A holomorphic sphere in the symmetric product that passes at `0` through the divisor of the
points `p k`, at which the forms with the primitives `h i` have a non-zero determinant, is
constant. -/
theorem eq_apply_zero_of_det_ne_zero {h : Fin d → S → S → ℂ} (hh : ∀ i, IsPrimitiveSystem (h i))
    {p : Fin d → S}
    (hdet : (Matrix.of fun i k => deriv (h i (p k) ∘ (chartAt ℂ (p k)).symm)
      (chartAt ℂ (p k) (p k))).det ≠ 0)
    {u v : ℂ → SymmetricProductSpace S d} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 = mk p) (z : ℂ) : u z = u 0 :=
  eq_of_eventually_eq hu (eventually_eq_apply_zero hh hdet hu
    (fun i z => traceDeriv_eq_zero (hh i) hu hv huv z) h0) z

end

end FloerAnalysis.Diag
