import Canon.Analysis.Complex.TopologicalRecursion.BakerAkhiezer
import Canon.Analysis.Complex.TopologicalRecursion.Basic.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Basic

noncomputable section

open Filter Topology Polynomial

namespace TopologicalRecursion.Sanity

open SpectralCurveChart

theorem isSimplyConnected_univ : IsSimplyConnected (Set.univ : Set ℂ) := by
  have := (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
  exact SimplyConnectedSpace.ofContractible _

/-- The plane chart: `U = ℂ`, `x = a z`, prime form `p - q`, and a meromorphic `y dx`. -/
def planeChart (a : ℂ) (ydx : ℂ → ℂ) (h : MeromorphicOn ydx Set.univ) : SpectralCurveChart where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  isSimplyConnected_domain := isSimplyConnected_univ
  x p := a * p
  meromorphicOn_x := (analyticOnNhd_const.mul analyticOnNhd_id).meromorphicOn
  ydx := ydx
  meromorphicOn_ydx := h
  primeForm p q := p - q
  analyticOnNhd_primeForm _ _ := analyticOnNhd_id.sub analyticOnNhd_const
  primeForm_swap p _ q _ := (neg_sub p q).symm
  primeForm_eq_zero_iff _ _ _ _ := sub_eq_zero
  hasDerivAt_primeForm q _ := (hasDerivAt_id' q).sub_const q

section plane

variable (a : ℂ) (ydx : ℂ → ℂ) (h : MeromorphicOn ydx Set.univ)

@[simp] theorem planeChart_x : (planeChart a ydx h).x = fun p => a * p := rfl
@[simp] theorem planeChart_ydx : (planeChart a ydx h).ydx = ydx := rfl
@[simp] theorem planeChart_primeForm : (planeChart a ydx h).primeForm = fun p q => p - q := rfl
theorem mem_planeChart (z : ℂ) : z ∈ (planeChart a ydx h).domain := Set.mem_univ z

end plane

/-- The segment `a ⇝ b` as a path in a set `U` containing every point. -/
def seg {U : Set ℂ} (hU : ∀ z, z ∈ U) (a b : ℂ) : Path (⟨a, hU a⟩ : U) ⟨b, hU b⟩ where
  toFun t := ⟨Path.segment a b t, hU _⟩
  continuous_toFun := (Path.segment a b).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a b).source
  target' := Subtype.ext (Path.segment a b).target

theorem seg_map {U : Set ℂ} (hU : ∀ z, z ∈ U) (a b : ℂ) :
    (seg hU a b).map continuous_subtype_val = Path.segment a b := by
  ext t; rfl

theorem pathIntegral_seg_const {U : Set ℂ} (hU : ∀ z, z ∈ U) (a b c : ℂ) :
    pathIntegral (seg hU a b) (fun _ => c) = c * (b - a) := by
  rw [pathIntegral, seg_map, curveIntegral_segment_const]; simp

theorem pathIntegral_zero {U : Set ℂ} {a b : U} (γ : Path a b) :
    pathIntegral γ (fun _ => 0) = 0 := by
  simp [pathIntegral]

theorem pathIntegral_refl {U : Set ℂ} (a : U) (f : ℂ → ℂ) : pathIntegral (Path.refl a) f = 0 := by
  rw [pathIntegral, show (Path.refl a).map continuous_subtype_val = Path.refl (a : ℂ) by
    ext t; rfl, curveIntegral_refl]

theorem pathIntegral_seg_trans_refl {U : Set ℂ} (hU : ∀ z, z ∈ U) (a b : ℂ) {f : ℂ → ℂ}
    (hf : Continuous f) :
    pathIntegral ((seg hU a b).trans (Path.refl _)) f = pathIntegral (seg hU a b) f := by
  have h : CurveIntegrable (fun p => f p • ContinuousLinearMap.id ℂ ℂ) (Path.segment a b) :=
    curveIntegrable_segment.2 <| Continuous.intervalIntegrable
      (by simp only [AffineMap.lineMap_apply]; fun_prop) _ _
  rw [pathIntegral, Path.map_trans, seg_map, show (Path.refl (⟨b, hU b⟩ : U)).map
    continuous_subtype_val = Path.refl b by ext t; rfl,
    curveIntegral_trans h (CurveIntegrable.refl _ _), curveIntegral_refl, add_zero, pathIntegral,
    seg_map]

theorem pathIntegral_seg_trans_refl_const {U : Set ℂ} (hU : ∀ z, z ∈ U) (a b c : ℂ) :
    pathIntegral ((seg hU a b).trans (Path.refl _)) (fun _ => c) = c * (b - a) := by
  rw [pathIntegral_seg_trans_refl hU a b continuous_const, pathIntegral_seg_const]

theorem mem_segment_of_mem_uIcc {a b : ℂ} {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    AffineMap.lineMap a b t ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  exact ⟨t, Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht, rfl⟩

/-- The integral of `f` along a segment, by a primitive `F` of `f`. -/
theorem pathIntegral_seg_eq_sub {U : Set ℂ} (hU : ∀ z, z ∈ U) {a b : ℂ} {f F : ℂ → ℂ}
    (hf : ContinuousOn f (segment ℝ a b)) (hF : ∀ z ∈ segment ℝ a b, HasDerivAt F (f z) z) :
    pathIntegral (seg hU a b) f = F b - F a := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (AffineMap.lineMap a b t : ℂ)) (b - a) t :=
    fun _ => AffineMap.hasDerivAt_lineMap
  rw [pathIntegral, seg_map, curveIntegral_segment]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => F (AffineMap.lineMap a b t))
    (f' := fun t : ℝ => f (AffineMap.lineMap a b t) * (b - a))
    (fun t ht => (hF _ (mem_segment_of_mem_uIcc ht)).comp t (hd t))
    (ContinuousOn.intervalIntegrable <| (hf.comp
      (fun t _ => (hd t).continuousAt.continuousWithinAt) fun _ => mem_segment_of_mem_uIcc).mul
      continuousOn_const)
  simpa using h

/-- The integral of `f` along a segment reads `f` on the segment. -/
theorem pathIntegral_seg_congr {U : Set ℂ} (hU : ∀ z, z ∈ U) {a b : ℂ} {f g : ℂ → ℂ}
    (h : ∀ z ∈ segment ℝ a b, f z = g z) :
    pathIntegral (seg hU a b) f = pathIntegral (seg hU a b) g := by
  rw [pathIntegral, pathIntegral, seg_map, curveIntegral_segment, curveIntegral_segment]
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [h _ (mem_segment_of_mem_uIcc ht)]

/-- The integral of `f` along a segment that starts at `0` does not read `f` at `0`. -/
theorem pathIntegral_seg_eq_zero {U : Set ℂ} (hU : ∀ z, z ∈ U) {b : ℂ} (hb : b ≠ 0) {f : ℂ → ℂ}
    (hf : ∀ p ≠ 0, f p = 0) : pathIntegral (seg hU 0 b) f = 0 := by
  rw [pathIntegral, seg_map, curveIntegral_segment]
  refine (intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))
    (Filter.Eventually.of_forall fun t ht => ?_)).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have h0 : f (AffineMap.lineMap (0 : ℂ) b t) = 0 := hf _ <| by
    simp [AffineMap.lineMap_apply, ht.1.ne', hb]
  simp [h0]

theorem iterated_const {U : Set ℂ} {a b : U} (γ : Path a b) (L : ℂ)
    (h : ∀ c, pathIntegral γ (fun _ => c) = c * L) :
    ∀ (l : ℕ) (c : ℂ), iteratedPathIntegral γ l (fun _ => c) = c * L ^ l
  | 0, c => by simp [iteratedPathIntegral]
  | l + 1, c => by
    simp only [iteratedPathIntegral, iterated_const γ L h l c, h]; ring

/-- The iterated integral of a product along a segment is a power of the integral. -/
theorem iterated_seg_prod {U : Set ℂ} (hU : ∀ z, z ∈ U) {a b I : ℂ} {f : ℂ → ℂ}
    (hI : ∀ c, pathIntegral (seg hU a b) (fun z => c * f z) = c * I) :
    ∀ (l : ℕ) (c : ℂ) {w : (Fin l → ℂ) → ℂ},
      (∀ z, (∀ i, z i ∈ segment ℝ a b) → w z = c * ∏ i, f (z i)) →
      iteratedPathIntegral (seg hU a b) l w = c * I ^ l
  | 0, c, w, h => by simp [iteratedPathIntegral, h _ fun i => i.elim0]
  | l + 1, c, w, h => by
    rw [iteratedPathIntegral, pathIntegral_seg_congr (g := fun p => c * I ^ l * f p) hU
      fun p hp => ?_, hI, pow_succ, mul_assoc]
    rw [iterated_seg_prod hU hI l (c * f p) fun z hz => ?_]
    · ring
    · rw [h _ (Fin.cases hp hz), Fin.prod_univ_succ]
      simp [mul_assoc]

theorem iterated_zero {U : Set ℂ} {a b : U} (γ : Path a b) :
    ∀ l, iteratedPathIntegral γ l (fun _ => 0) = 0
  | 0 => rfl
  | l + 1 => by simp only [iteratedPathIntegral, iterated_zero γ l, pathIntegral_zero]

theorem coeff_zero_subst_exp (s : PowerSeries ℂ) (hs : PowerSeries.constantCoeff s = 0) :
    PowerSeries.coeff 0 (PowerSeries.subst s (PowerSeries.exp ℂ)) = 1 := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hs),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.mpr hs
    rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega), smul_zero]

theorem coeff_one_subst_exp (s : PowerSeries ℂ) (hs : PowerSeries.constantCoeff s = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst s (PowerSeries.exp ℂ)) = PowerSeries.coeff 1 s := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hs),
    finsum_eq_single _ 1]
  · simp [PowerSeries.coeff_exp]
  · intro d hd
    obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.mpr hs
    rw [mul_pow, PowerSeries.coeff_X_pow_mul']
    rcases d with _ | _ | d
    · simp
    · exact absurd rfl hd
    · rw [if_neg (by omega), smul_zero]

theorem coeff_zero_quantumCorrection (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ) {U : Set ℂ} {a b : U}
    (γ : Path a b) : PowerSeries.coeff 0 (quantumCorrection W γ) = 1 :=
  coeff_zero_subst_exp _ <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos rfl]

/-- The coefficient of `1/N` collects `W_3^(0)/3!` and `W_1^(1)`. -/
theorem coeff_one_quantumCorrection (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ) {U : Set ℂ} {a b : U}
    (γ : Path a b) : PowerSeries.coeff 1 (quantumCorrection W γ) =
      iteratedPathIntegral γ 3 (W 0 3) / 6 + iteratedPathIntegral γ 1 (W 1 1) := by
  rw [quantumCorrection, coeff_one_subst_exp _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos rfl])]
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

theorem quantumCorrection_zero {U : Set ℂ} {a b : U} (γ : Path a b) :
    quantumCorrection (fun _ _ _ => 0) γ = 1 := by
  have h0 : PowerSeries.mk (fun _ : ℕ => (0 : ℂ)) = 0 := by ext; simp
  ext n
  rw [quantumCorrection]
  simp only [iterated_zero, mul_zero, Finset.sum_const_zero, ite_self, h0]
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.zero', finsum_eq_single _ 0]
  · simp
  · intro d hd; simp [zero_pow hd]

/-- Test correlators: `W_1^(1) ≡ w`, `W_3^(0) ≡ u`, all others `0`. -/
def testCorrelators (w u : ℂ) : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ :=
  fun g l _ => if g = 1 ∧ l = 1 then w else if g = 0 ∧ l = 3 then u else 0

theorem testCorrelators_one_one (w u : ℂ) : testCorrelators w u 1 1 = fun _ => w := rfl
theorem testCorrelators_zero_three (w u : ℂ) : testCorrelators w u 0 3 = fun _ => u := rfl

theorem coeff_quantumCorrection_test {U : Set ℂ} {a b : U} (γ : Path a b) (L w u : ℂ)
    (h : ∀ c, pathIntegral γ (fun _ => c) = c * L) :
    PowerSeries.coeff 0 (quantumCorrection (testCorrelators w u) γ) = 1 ∧
      PowerSeries.coeff 1 (quantumCorrection (testCorrelators w u) γ) =
        w * L + u * L ^ 3 / 6 := by
  refine ⟨coeff_zero_quantumCorrection _ γ, ?_⟩
  rw [coeff_one_quantumCorrection, testCorrelators_zero_three, testCorrelators_one_one,
    iterated_const γ L h, iterated_const γ L h]
  ring

theorem deriv_const_mul_id (a : ℂ) : deriv (fun p : ℂ => a * p) = fun _ => a :=
  funext fun p => ((hasDerivAt_id' p).const_mul a).deriv.trans (mul_one a)

theorem sqrtDxRatio_plane (a : ℂ) (ydx : ℂ → ℂ) (h : MeromorphicOn ydx Set.univ)
    {u v : (planeChart a ydx h).domain} (γ : Path u v) :
    (planeChart a ydx h).sqrtDxRatio γ = 1 := by
  simp only [sqrtDxRatio, planeChart_x, deriv_const_mul_id, deriv_const', zero_div,
    pathIntegral_zero, Complex.exp_zero]

theorem negN_single (a : ℂ) (f : PowerSeries ℂ) :
    WKBSeries.negN (AddMonoidAlgebra.single a f) =
      AddMonoidAlgebra.single (-a) (PowerSeries.rescale (-1 : ℂ) f) := by
  simp [WKBSeries.negN, AddMonoidAlgebra.mapRingHom_single]

theorem rescale_C' (s r : ℂ) : PowerSeries.rescale s (PowerSeries.C r) = PowerSeries.C r := by
  ext n; simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hn <;> simp [hn]

/-- On the plane chart with `x = a z`, `y dx = c dz` and `W = 0`, the kernel from `u` to `v` is
`e^{-N c (v - u)} / (a (v - u))`: the exponent is `-N ∫_u^v y dx` and
`√(E² dx dx) = (v - u) a`. -/
theorem formalKernel_plane (a c u v : ℂ) :
    (planeChart a (fun _ => c) (MeromorphicOn.const c)).formalKernel (fun _ _ _ => 0)
        (seg (mem_planeChart a _ _) u v) =
      AddMonoidAlgebra.single (-(c * (v - u))) (PowerSeries.C ((v - u) * a)⁻¹) := by
  rw [formalKernel, sqrtDxRatio_plane, quantumCorrection_zero, planeChart_ydx,
    pathIntegral_seg_const]
  simp [PowerSeries.smul_eq_C_mul]

/-- Easiest instance of the reciprocity of `K_N`: `K_{-N}(η, ξ) = -K_N(ξ, η)` on the plane chart
(the sign the near-diagonal normalisation forces).
PARTLY OUTSIDE THE REGIME: the theorem is stated for all `u`, `v`, `a`. At `u = v` and at `a = 0`
both sides are `0` by the convention `0⁻¹ = 0` (`formalKernel_diag`,
`formalKernel_of_deriv_x_eq_zero`): there the theorem certifies the convention only, not the
source's kernel, which is not given by this formula there (Eynard–Orantin, p. 45). -/
theorem formalKernel_plane_negN_swap (a c u v : ℂ) :
    WKBSeries.negN ((planeChart a (fun _ => c) (MeromorphicOn.const c)).formalKernel
        (fun _ _ _ => 0) (seg (mem_planeChart a _ _) v u)) =
      -(planeChart a (fun _ => c) (MeromorphicOn.const c)).formalKernel (fun _ _ _ => 0)
        (seg (mem_planeChart a _ _) u v) := by
  rw [formalKernel_plane, formalKernel_plane, negN_single, rescale_C',
    ← AddMonoidAlgebra.single_neg, ← map_neg]
  congr 2
  · ring
  · rw [show (u - v) * a = -((v - u) * a) by ring, inv_neg]

/-- With `W_1^(1) ≡ w`, `W_3^(0) ≡ u` on the plane chart (`x = z`, `y dx = 0`), from `0` to `2`:
`K_N = 1/2 + N⁻¹ (w + 2u/3) + O(N⁻²)`, i.e. `N^{-1}` collects `W_1^(1)` and `W_3^(0)/3!`. -/
theorem formalKernel_plane_coeff (w u : ℂ) :
    PowerSeries.coeff 0 (((planeChart 1 (fun _ => 0) (MeromorphicOn.const 0)).formalKernel
        (testCorrelators w u) (seg (mem_planeChart 1 _ _) 0 2)).coeff 0) = 1 / 2 ∧
      PowerSeries.coeff 1 (((planeChart 1 (fun _ => 0) (MeromorphicOn.const 0)).formalKernel
        (testCorrelators w u) (seg (mem_planeChart 1 _ _) 0 2)).coeff 0) =
        w + 2 * u / 3 := by
  obtain ⟨h0, h1⟩ := coeff_quantumCorrection_test (seg (mem_planeChart 1 (fun _ => 0)
    (MeromorphicOn.const 0)) 0 2) (2 - 0) w u (pathIntegral_seg_const _ 0 2)
  rw [formalKernel, sqrtDxRatio_plane, planeChart_ydx, pathIntegral_zero, neg_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_smul, map_smul, h0, h1]
  simp
  ring

/-- The chart `x = e^z`, `y dx = 0`, prime form `p - q` on `U = ℂ`. -/
def expChart : SpectralCurveChart where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  isSimplyConnected_domain := isSimplyConnected_univ
  x := Complex.exp
  meromorphicOn_x := analyticOnNhd_cexp.meromorphicOn
  ydx _ := 0
  meromorphicOn_ydx := MeromorphicOn.const 0
  primeForm p q := p - q
  analyticOnNhd_primeForm _ _ := analyticOnNhd_id.sub analyticOnNhd_const
  primeForm_swap p _ q _ := (neg_sub p q).symm
  primeForm_eq_zero_iff _ _ _ _ := sub_eq_zero
  hasDerivAt_primeForm q _ := (hasDerivAt_id' q).sub_const q

theorem mem_expChart (z : ℂ) : z ∈ expChart.domain := Set.mem_univ z

/-- On `x = e^z` (`y dx = 0`, `W = 0`) from `0` to `2`:
`√(E(2,0)² dx(2) dx(0)) = 2 · √(e² · 1) = 2e` (the root continued from `dx(0)` along the path),
so `K_N = 1/(2e)`. -/
theorem formalKernel_exp :
    expChart.formalKernel (fun _ _ _ => 0) (seg mem_expChart 0 2) =
      AddMonoidAlgebra.single 0 (PowerSeries.C (2 * Complex.exp 1)⁻¹) := by
  have hr : (fun p => deriv (deriv expChart.x) p / deriv expChart.x p) = fun _ => 1 :=
    funext fun p => by simp [expChart, Complex.exp_ne_zero]
  have hy : expChart.ydx = fun _ => 0 := rfl
  rw [formalKernel, sqrtDxRatio, hr, hy, quantumCorrection_zero]
  simp only [pathIntegral_seg_const]
  norm_num [expChart, PowerSeries.smul_eq_C_mul]

theorem meromorphicOn_test : MeromorphicOn (fun p : ℂ => p⁻¹ - (p ^ 2)⁻¹) Set.univ :=
  fun z _ => ((MeromorphicAt.id z).inv).sub (((MeromorphicAt.id z).pow 2).inv)

/-- The test curve: `x = z`, `y dx = (1/z - 1/z²) dz`. -/
abbrev testChart : SpectralCurveChart := planeChart 1 _ meromorphicOn_test

/-- Off the pole `p = 0` the form `y dx - dV_α + t_α dz_α/z_α` of the test curve vanishes. (At
`p = 0` the left side is also `0`, by the conventions `0⁻¹ = 0` and `deriv` of a function that
is not differentiable: no row rests on that value.) -/
theorem regularizedForm_test {p : ℂ} (hp : p ≠ 0) : testChart.regularizedForm id X 1 p = 0 := by
  have hd : deriv (fun q : ℂ => q⁻¹) p = -(p ^ 2)⁻¹ := (hasDerivAt_inv hp).deriv
  simp only [regularizedForm, planeChart_ydx, eval_X, id_eq, hd, deriv_id]
  ring

/-- The pole at `0` with `ζ_α = z`, `V_α = z_α = 1/z`, `t_α = 1`. -/
abbrev testPole : testChart.PoleData where
  point := ⟨0, Set.mem_univ 0⟩
  localParam := id
  analyticAt_localParam := analyticAt_id
  localParam_point := rfl
  deriv_localParam_ne_zero := by simp
  potential := X
  coeff_potential_zero := coeff_X_zero
  temperature := 1
  regular := ⟨fun _ => 0, analyticAt_const, by
    filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 0)
    exact regularizedForm_test hp⟩

/-- `∫_α^2 (y dx - dV_α + t_α dz_α/z_α) = 0` for the test pole, along the segment from `α = 0`:
the integrand vanishes at every point of the segment but its starting point, and the integral
does not read the value there. -/
theorem pathIntegral_regularizedForm_test :
    pathIntegral (seg (mem_planeChart 1 _ meromorphicOn_test) 0 2)
      (testChart.regularizedForm testPole.localParam testPole.potential testPole.temperature) =
      0 :=
  pathIntegral_seg_eq_zero _ two_ne_zero fun _ => regularizedForm_test

theorem log_inv_two : Complex.log (2 : ℂ)⁻¹ = -Complex.log 2 := by
  refine Complex.log_inv 2 ?_
  have : (2 : ℂ).arg = 0 := by simp
  rw [this]; exact Real.pi_pos.ne

/-- `ψ_{α,N}(2) = e^{-N (V_α(2) - t_α ln z_α(2))} / 2 = e^{-N(1/2 + ln 2)} / 2` for the test pole
(`V_α = 1/z`, `t_α = 1`, `z_α(2) = 1/2`, `√(E(2,0)² dx dζ_α) = 2`). -/
theorem bakerAkhiezer_test :
    testChart.bakerAkhiezer (fun _ _ _ => 0) testPole (seg (mem_planeChart 1 _ _) 0 2)
        (Path.refl _) =
      AddMonoidAlgebra.single (-(1 / 2 + Complex.log 2)) (PowerSeries.C (1 / 2)) := by
  show AddMonoidAlgebra.single _ _ = _
  rw [pathIntegral_regularizedForm_test, pathIntegral_refl, quantumCorrection_zero,
    sqrtDxRatio_plane]
  simp [log_inv_two, PowerSeries.smul_eq_C_mul]

/-- `φ_{α,N}(2) = ψ_{α,-N}(2) = e^{N(1/2 + ln 2)} / 2` for the test pole. -/
theorem dualBakerAkhiezer_test :
    testChart.dualBakerAkhiezer (fun _ _ _ => 0) testPole (seg (mem_planeChart 1 _ _) 0 2)
        (Path.refl _) =
      AddMonoidAlgebra.single (1 / 2 + Complex.log 2) (PowerSeries.C (1 / 2)) := by
  show WKBSeries.negN _ = _
  rw [bakerAkhiezer_test, negN_single, rescale_C', neg_neg]

/-- The flat curve `x = z`, `y dx = 0`. -/
abbrev flatChart : SpectralCurveChart := planeChart 1 (fun _ => 0) (MeromorphicOn.const 0)

/-- A regular point `0` of `y dx = 0` as pole data: `ζ_α = z`, `V_α = 0`, `t_α = 0`. -/
abbrev flatPole : flatChart.PoleData where
  point := ⟨0, Set.mem_univ 0⟩
  localParam := id
  analyticAt_localParam := analyticAt_id
  localParam_point := rfl
  deriv_localParam_ne_zero := by simp
  potential := 0
  coeff_potential_zero := coeff_zero 0
  temperature := 0
  regular := ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun p => by
    simp [regularizedForm]⟩

theorem bakerAkhiezer_flat (w u : ℂ) :
    flatChart.bakerAkhiezer (testCorrelators w u) flatPole (seg (mem_planeChart 1 _ _) 0 2)
        (Path.refl _) =
      AddMonoidAlgebra.single 0 ((2 : ℂ)⁻¹ • quantumCorrection (testCorrelators w u)
        ((seg (mem_planeChart 1 (fun _ => 0) (MeromorphicOn.const 0)) 0 2).trans
          (Path.refl _))) := by
  have hreg : flatChart.regularizedForm flatPole.localParam flatPole.potential
      flatPole.temperature = fun _ => 0 := funext fun p => by simp [regularizedForm]
  show AddMonoidAlgebra.single _ _ = _
  rw [hreg, pathIntegral_zero, pathIntegral_refl, sqrtDxRatio_plane]
  simp [flatPole]

/-- With `W_1^(1) ≡ w` and base point `o = ξ = 2`, the `N^{-1}` term of `ψ_{α,N}(2)` is
`w · ∫_α^2 dz / E-normalisation = w`: the correction runs over the whole path `α ⇝ o ⇝ ξ`. -/
theorem bakerAkhiezer_flat_coeff (w : ℂ) :
    PowerSeries.coeff 1 ((flatChart.bakerAkhiezer (testCorrelators w 0) flatPole
      (seg (mem_planeChart 1 _ _) 0 2) (Path.refl _)).coeff 0) = w := by
  obtain ⟨-, h1⟩ := coeff_quantumCorrection_test ((seg (mem_planeChart 1 (fun _ => 0)
    (MeromorphicOn.const 0)) 0 2).trans (Path.refl _)) (2 - 0) w 0
    (pathIntegral_seg_trans_refl_const _ 0 2)
  rw [bakerAkhiezer_flat, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_smul, h1]
  simp; ring

/-- `φ_{α,N} = ψ_{α,-N}` flips the `N^{-1}` term: it is `-w` where `ψ`'s is `w`. -/
theorem dualBakerAkhiezer_flat_coeff (w : ℂ) :
    PowerSeries.coeff 1 ((flatChart.dualBakerAkhiezer (testCorrelators w 0) flatPole
      (seg (mem_planeChart 1 _ _) 0 2) (Path.refl _)).coeff 0) = -w := by
  obtain ⟨-, h1⟩ := coeff_quantumCorrection_test ((seg (mem_planeChart 1 (fun _ => 0)
    (MeromorphicOn.const 0)) 0 2).trans (Path.refl _)) (2 - 0) w 0
    (pathIntegral_seg_trans_refl_const _ 0 2)
  show PowerSeries.coeff 1 ((WKBSeries.negN _).coeff 0) = -w
  rw [bakerAkhiezer_flat, negN_single, neg_zero,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, PowerSeries.coeff_rescale, map_smul, h1]
  simp; ring

/-- On the plane chart, `E + r[ξ,-η]` adds `r (1/(p - ξ) - 1/(p - η)) dp` to `y dx`: residue `+r`
at `ξ` and `-r` at `η`. -/
theorem rankOnePerturbation_plane (a r : ℂ) (ydx : ℂ → ℂ) (h : MeromorphicOn ydx Set.univ)
    (ξ η p : ℂ) :
    ((planeChart a ydx h).rankOnePerturbation r ⟨ξ, Set.mem_univ ξ⟩ ⟨η, Set.mem_univ η⟩).ydx p =
      ydx p + r * ((p - ξ)⁻¹ - (p - η)⁻¹) := by
  simp [rankOnePerturbation, thirdKindDifferential]

/-- Degenerate case: `E + r[ξ,-ξ] = E` (the two extra poles cancel). -/
theorem rankOnePerturbation_self (C : SpectralCurveChart) (r : ℂ) (ξ : C.domain) :
    C.rankOnePerturbation r ξ ξ = C := by
  cases C
  simp only [rankOnePerturbation, thirdKindDifferential, sub_self, mul_zero, add_zero]

section Bridge

open Manifold
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι] {S : SpectralCurve X ι} {κ : Matrix (Fin S.genus) (Fin S.genus) ℂ}
  (F : S.FundamentalChart κ)

/-- `W_2^{(0)} = B_κ` in `dz dz`, for the `κ` of the chart:
`W 0 2 (z₀, z₁) = B_κ(φ z₀, φ z₁) (x ∘ φ)'(z₀) (x ∘ φ)'(z₁)`. -/
theorem correlatorFamily_zero_two (z : Fin 2 → ℂ) :
    F.correlatorFamily 0 2 z = S.modifiedBergman κ (F.embedding (z 0)) (F.embedding (z 1)) *
      deriv (S.x ∘ F.embedding) (z 0) * deriv (S.x ∘ F.embedding) (z 1) := by
  simp only [SpectralCurve.FundamentalChart.correlatorFamily, SpectralCurve.correlator,
    Fin.prod_univ_succ, Fin.prod_univ_zero, Function.comp_apply, Fin.succ_zero_eq_one, mul_one,
    mul_assoc]

end Bridge

theorem deriv_sq (z : ℂ) : deriv (fun p : ℂ => p ^ 2) z = 2 * z := by simp

/-- The Airy curve in its global coordinate `z` (`φ = id`, `U = ℂ`) with prime form `z - w`, at
`κ = 0` (the curve has no form `du_j`, so `κ` is the empty matrix and `B_κ = B`): the law
`∂_z ∂_w ln(z - w) = 1/(z - w)² = B(z, w) · 2z · 2w` holds off `z = 0`, `w = 0`. -/
def airyChart : airyCurve.FundamentalChart 0 where
  isSymm := Matrix.isSymm_zero
  domain := Set.univ
  isOpen_domain := isOpen_univ
  isSimplyConnected_domain := isSimplyConnected_univ
  embedding := id
  contMDiffOn_embedding := contMDiffOn_id
  injOn_embedding := Set.injOn_id _
  primeForm p q := p - q
  analyticOnNhd_primeForm _ _ := analyticOnNhd_id.sub analyticOnNhd_const
  primeForm_swap p _ q _ := (neg_sub p q).symm
  primeForm_eq_zero_iff _ _ _ _ := sub_eq_zero
  hasDerivAt_primeForm q _ := (hasDerivAt_id' q).sub_const q
  deriv_logDeriv_primeForm z _ w _ hzw _ hz _ hw := by
    change deriv (fun p : ℂ => p ^ 2) z ≠ 0 at hz
    change deriv (fun p : ℂ => p ^ 2) w ≠ 0 at hw
    rw [airy_bergman]
    change _ = 1 / (4 * z * w * (z - w) ^ 2) * deriv (fun p : ℂ => p ^ 2) z *
      deriv (fun p : ℂ => p ^ 2) w
    rw [deriv_sq] at hz hw ⊢
    rw [deriv_sq]
    have hz0 : z ≠ 0 := by simpa using hz
    have hw0 : w ≠ 0 := by simpa using hw
    have hzw' : z - w ≠ 0 := sub_ne_zero.2 hzw
    have hl : (fun z' : ℂ => logDeriv (fun q => z' - q) w) = fun z' => -(z' - w)⁻¹ := by
      funext z'
      rw [logDeriv_apply, deriv_const_sub, deriv_id'', div_eq_mul_inv, neg_one_mul]
    have hd : HasDerivAt (fun z' : ℂ => -(z' - w)⁻¹) ((z - w) ^ 2)⁻¹ z := by
      have h := (((hasDerivAt_id' z).sub_const w).inv hzw').neg
      rw [neg_div, neg_neg, one_div] at h
      exact h
    rw [hl, hd.deriv]
    field_simp
    ring

/-- On the Airy chart `W_2^{(0)}(z₀, z₁) = 1/(z₀ - z₁)²` in `dz dz` off `z = 0`: the `dx dx`
coefficient `1/(4 z₀ z₁ (z₀ - z₁)²)` of `Basic` times `dx/dz = 2z` at each point. -/
theorem airyChart_correlatorFamily (z : Fin 2 → ℂ) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) :
    airyChart.correlatorFamily 0 2 z = 1 / (z 0 - z 1) ^ 2 := by
  rw [correlatorFamily_zero_two, airy_bergman]
  change 1 / (4 * z 0 * z 1 * (z 0 - z 1) ^ 2) * deriv (fun p : ℂ => p ^ 2) (z 0) *
    deriv (fun p : ℂ => p ^ 2) (z 1) = _
  rw [deriv_sq, deriv_sq]
  by_cases h : z 0 - z 1 = 0
  · simp [h]
  · field_simp
    ring

section Airy

/-- `W_3^{(0)} = dz₀ dz₁ dz₂ / (2 z₀² z₁² z₂²)` on the Airy chart. -/
theorem airyChart_correlatorFamily_zero_three (z : Fin 3 → ℂ) (hz : ∀ i, z i ≠ 0) :
    airyChart.correlatorFamily 0 3 z = 1 / 2 * ∏ i, (z i ^ 2)⁻¹ := by
  have h : airyChart.embedding ∘ z = ![z 0, z 1, z 2] := by
    ext i; fin_cases i <;> rfl
  simp only [SpectralCurve.FundamentalChart.correlatorFamily, h]
  change _ * ∏ i : Fin 3, deriv (fun p : ℂ => p ^ 2) (z i) = _
  simp only [deriv_sq, Fin.prod_univ_three]
  refine (by ring : _ = _).trans
    ((airy_correlator_zero_two _ _ _ (hz 0) (hz 1) (hz 2)).trans ?_)
  rw [one_div, one_div, mul_inv, mul_inv, mul_inv]
  ring

/-- `W_1^{(1)} = dz / (16 z⁴)` on the Airy chart. -/
theorem airyChart_correlatorFamily_one_one (z : Fin 1 → ℂ) (hz : z 0 ≠ 0) :
    airyChart.correlatorFamily 1 1 z = 1 / 16 * ∏ i, (z i ^ 4)⁻¹ := by
  have h : airyChart.embedding ∘ z = ![z 0] := by
    ext i; fin_cases i; rfl
  simp only [SpectralCurve.FundamentalChart.correlatorFamily, h]
  change _ * ∏ i : Fin 1, deriv (fun p : ℂ => p ^ 2) (z i) = _
  rw [airy_correlator_one_zero _ hz, Fin.prod_univ_one, Fin.prod_univ_one, deriv_sq]
  field_simp
  ring

theorem mem_airyChart (z : ℂ) : z ∈ airyChart.toSpectralCurveChart.domain := Set.mem_univ z

/-- The first correction of the kernel of the Airy curve, for a segment `η ⇝ ξ` that avoids the
branch point. -/
theorem coeff_one_quantumCorrection_airyChart {η ξ : ℂ} (h0 : 0 ∉ segment ℝ η ξ) :
    PowerSeries.coeff 1 (quantumCorrection airyChart.correlatorFamily (seg mem_airyChart η ξ)) =
      (η⁻¹ - ξ⁻¹) ^ 3 / 12 + (η⁻¹ ^ 3 - ξ⁻¹ ^ 3) / 48 := by
  have hne : ∀ z ∈ segment ℝ η ξ, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have h2 : ∀ c : ℂ, pathIntegral (seg mem_airyChart η ξ) (fun z => c * (z ^ 2)⁻¹) =
      c * (η⁻¹ - ξ⁻¹) := fun c => by
    refine (pathIntegral_seg_eq_sub (F := fun z => -(c * z⁻¹)) mem_airyChart
      (fun z hz => ?_) fun z hz => ?_).trans (by ring)
    · have := pow_ne_zero 2 (hne z hz)
      fun_prop (disch := assumption)
    · exact ((hasDerivAt_inv (hne z hz)).const_mul c).neg.congr_deriv (by ring)
  have h4 : ∀ c : ℂ, pathIntegral (seg mem_airyChart η ξ) (fun z => c * (z ^ 4)⁻¹) =
      c * ((η⁻¹ ^ 3 - ξ⁻¹ ^ 3) / 3) := fun c => by
    refine (pathIntegral_seg_eq_sub (F := fun z => -(c * (z⁻¹ ^ 3 / 3))) mem_airyChart
      (fun z hz => ?_) fun z hz => ?_).trans (by ring)
    · have := pow_ne_zero 4 (hne z hz)
      fun_prop (disch := assumption)
    · refine ((((hasDerivAt_inv (hne z hz)).pow 3).div_const 3).const_mul c).neg.congr_deriv ?_
      push_cast
      ring
  rw [coeff_one_quantumCorrection,
    iterated_seg_prod mem_airyChart h2 3 (1 / 2) fun z hz =>
      airyChart_correlatorFamily_zero_three z fun i => hne _ (hz i),
    iterated_seg_prod mem_airyChart h4 1 (1 / 16) fun z hz =>
      airyChart_correlatorFamily_one_one z (hne _ (hz 0))]
  ring

/-- The kernel of the Airy curve, for a segment `η ⇝ ξ` that avoids the branch point, is
`e^{-(2/3) N (ξ³ - η³)} (1 + N⁻¹ ((1/η - 1/ξ)³/12 + (1/η³ - 1/ξ³)/48) + O(N⁻²))` divided by
`√(4 ξ η) (ξ - η)`. This is the expansion of the Airy kernel
`(ψ(x) φ'(x') - ψ'(x) φ(x')) / (x - x')`, `x = ξ²`, `x' = η²`, for a decaying solution `ψ` and a
growing solution `φ` of the Airy equation (`ComplementaryLemmas.Airy.kernelCorrection_eq`). -/
theorem formalKernel_airy {η ξ : ℂ} (h0 : 0 ∉ segment ℝ η ξ) :
    ∃ (c : ℂ) (f : PowerSeries ℂ), c ^ 2 = (4 * ξ * η * (ξ - η) ^ 2)⁻¹ ∧
      PowerSeries.coeff 0 f = 1 ∧
      PowerSeries.coeff 1 f = (η⁻¹ - ξ⁻¹) ^ 3 / 12 + (η⁻¹ ^ 3 - ξ⁻¹ ^ 3) / 48 ∧
      airyChart.toSpectralCurveChart.formalKernel airyChart.correlatorFamily
        (seg mem_airyChart η ξ) =
        AddMonoidAlgebra.single (-(2 / 3 * (ξ ^ 3 - η ^ 3))) (c • f) := by
  have hne : ∀ z ∈ segment ℝ η ξ, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
  have hη : η ≠ 0 := hne η (left_mem_segment ℝ η ξ)
  have hξ : ξ ≠ 0 := hne ξ (right_mem_segment ℝ η ξ)
  have hx : deriv airyChart.toSpectralCurveChart.x = fun p => 2 * p := funext deriv_sq
  have hy : airyChart.toSpectralCurveChart.ydx = fun p => 2 * p ^ 2 := funext fun p =>
    (congrArg (p * ·) (deriv_sq p)).trans (by ring)
  have hlog : ∀ z ∈ segment ℝ η ξ, z / η ∈ Complex.slitPlane := fun z hz => by
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hz' : z = (z / η).re * η := by
      rw [← (div_eq_iff hη : z / η = _ ↔ _)]
      exact Complex.ext rfl h.2
    generalize (z / η).re = r at h hz'
    have hs : 0 < 1 - r := by linarith [h.1]
    refine h0 ((convex_segment η ξ).segment_subset (left_mem_segment ℝ η ξ) hz
      ⟨-r / (1 - r), 1 / (1 - r), div_nonneg (neg_nonneg.2 h.1) hs.le,
        div_nonneg zero_le_one hs.le, by rw [← add_div, neg_add_eq_sub, div_self hs.ne'], ?_⟩)
    rw [hz', Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hr : airyChart.toSpectralCurveChart.sqrtDxRatio (seg mem_airyChart η ξ) ^ 2 = ξ / η := by
    rw [sqrtDxRatio, ← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero, hx,
      pathIntegral_seg_congr (g := fun z => z⁻¹) mem_airyChart fun z hz => ?_,
      pathIntegral_seg_eq_sub (F := fun z => Complex.log (z / η)) mem_airyChart
      (fun z hz => ?_) fun z hz => ?_]
    · rw [div_self hη, Complex.log_one, sub_zero, Complex.exp_log (div_ne_zero hξ hη)]
    · have := hne z hz
      fun_prop (disch := assumption)
    · exact (((hasDerivAt_id' z).div_const η).clog (hlog z hz)).congr_deriv (by
        have := hne z hz
        field_simp)
    · have := hne z hz
      simp
      field_simp
  refine ⟨((ξ - η) * (2 * η) * airyChart.toSpectralCurveChart.sqrtDxRatio
    (seg mem_airyChart η ξ))⁻¹, _, ?_, coeff_zero_quantumCorrection _ _,
    coeff_one_quantumCorrection_airyChart h0, ?_⟩
  · rw [inv_pow, mul_pow, hr]
    field_simp
    ring
  · rw [formalKernel, hy, hx, pathIntegral_seg_eq_sub (F := fun z => 2 / 3 * z ^ 3) mem_airyChart
      (by fun_prop) fun z _ => ((hasDerivAt_pow 3 z).const_mul (2 / 3)).congr_deriv (by
        push_cast
        ring), ← mul_sub]
    rfl

/-- The Airy curve `x = z²`, `y = z` in the coordinate `w = 1/z` at its pole `z = ∞`. -/
def airyPoleChart : SpectralCurveChart where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  isSimplyConnected_domain := isSimplyConnected_univ
  x w := w⁻¹ ^ 2
  meromorphicOn_x z _ := (MeromorphicAt.id z).inv.pow 2
  ydx w := -2 * w⁻¹ ^ 4
  meromorphicOn_ydx z _ := (MeromorphicAt.const (-2) z).mul ((MeromorphicAt.id z).inv.pow 4)
  primeForm p q := p - q
  analyticOnNhd_primeForm _ _ := analyticOnNhd_id.sub analyticOnNhd_const
  primeForm_swap p _ q _ := (neg_sub p q).symm
  primeForm_eq_zero_iff _ _ _ _ := sub_eq_zero
  hasDerivAt_primeForm q _ := (hasDerivAt_id' q).sub_const q

theorem mem_airyPoleChart (z : ℂ) : z ∈ airyPoleChart.domain := Set.mem_univ z

theorem regularizedForm_airyPole {p : ℂ} (hp : p ≠ 0) :
    airyPoleChart.regularizedForm id (C (2 / 3) * X ^ 3) 0 p = 0 := by
  have h : HasDerivAt (fun w : ℂ => (C (2 / 3) * X ^ 3 : ℂ[X]).eval (id w)⁻¹)
      (-2 * p⁻¹ ^ 4) p := by
    refine ((((hasDerivAt_inv hp).pow 3).const_mul (2 / 3 : ℂ)).congr_deriv
      ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
    push_cast
    ring
  rw [regularizedForm, h.deriv, zero_mul, sub_zero]
  exact sub_self _

/-- The pole `α = ∞` of the Airy curve: `ζ_α = w`, `V_α = (2/3) z_α³`, `t_α = 0`. -/
abbrev airyPole : airyPoleChart.PoleData where
  point := ⟨0, mem_airyPoleChart 0⟩
  localParam := id
  analyticAt_localParam := analyticAt_id
  localParam_point := rfl
  deriv_localParam_ne_zero := by simp
  potential := C (2 / 3) * X ^ 3
  coeff_potential_zero := by simp
  temperature := 0
  regular := ⟨fun _ => 0, analyticAt_const, by
    filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 0)
    exact regularizedForm_airyPole hp⟩

/-- The correlators of the Airy curve in the coordinate `w = 1/z`, continued to the pole `w = 0`. -/
def airyPoleCorrelators (g l : ℕ) : (Fin l → ℂ) → ℂ :=
  extendFrom {w | ∀ i, w i ≠ 0} fun w =>
    airyChart.correlatorFamily g l (fun i => (w i)⁻¹) * ∏ i, -(w i ^ 2)⁻¹

theorem airyPoleCorrelators_eq {g l : ℕ} {f : (Fin l → ℂ) → ℂ} (hf : Continuous f)
    (h : ∀ w, (∀ i, w i ≠ 0) →
      airyChart.correlatorFamily g l (fun i => (w i)⁻¹) * ∏ i, -(w i ^ 2)⁻¹ = f w) :
    airyPoleCorrelators g l = f := by
  have hd : Dense {w : Fin l → ℂ | ∀ i, w i ≠ 0} := by
    convert dense_pi (s := fun _ : Fin l => ({0}ᶜ : Set ℂ)) Set.univ
      fun _ _ => dense_compl_singleton 0 using 1
    ext w
    simp
  funext w
  refine extendFrom_eq (hd w) ((hf.tendsto w |>.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (h v hv).symm

/-- At the pole `W_3^{(0)} = -dw₀ dw₁ dw₂ / 2`. -/
theorem airyPoleCorrelators_zero_three : airyPoleCorrelators 0 3 = fun _ => -(1 / 2) :=
  airyPoleCorrelators_eq continuous_const fun w hw => by
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    rw [airyChart_correlatorFamily_zero_three _ fun i => inv_ne_zero (hw i), Fin.prod_univ_three,
      Fin.prod_univ_three]
    field_simp

/-- At the pole `W_1^{(1)} = -w² dw / 16`. -/
theorem airyPoleCorrelators_one_one :
    airyPoleCorrelators 1 1 = fun w => -(1 / 16) * w 0 ^ 2 :=
  airyPoleCorrelators_eq (by fun_prop) fun w hw => by
    have h0 := hw 0
    rw [airyChart_correlatorFamily_one_one _ (inv_ne_zero h0), Fin.prod_univ_one,
      Fin.prod_univ_one]
    field_simp

/-- For the correlators `W_3^{(0)} = -dw₀ dw₁ dw₂ / 2` and `W_1^{(1)} = -w² dw / 16` of the Airy
curve, the first correction for the path from the pole `w = 0` to `w` is `-5 w³ / 48`. This is
`-5 / (48 z³)` in the coordinate `z = 1/w`: the first correction of the Airy function. -/
theorem coeff_one_quantumCorrection_airy {U : Set ℂ} (hU : ∀ z, z ∈ U)
    {W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ} (h3 : W 0 3 = fun _ => -(1 / 2))
    (h1 : W 1 1 = fun w => -(1 / 16) * w 0 ^ 2) (w : ℂ) :
    PowerSeries.coeff 1 (quantumCorrection W ((seg hU 0 w).trans (Path.refl _))) =
      -(5 / 48) * w ^ 3 := by
  rw [coeff_one_quantumCorrection, h3, h1,
    iterated_const _ w fun c => by rw [pathIntegral_seg_trans_refl_const, sub_zero]]
  simp only [iteratedPathIntegral, Fin.cons_zero]
  rw [pathIntegral_seg_trans_refl _ _ _ (by fun_prop),
    pathIntegral_seg_eq_sub (F := fun w => -(1 / 48) * w ^ 3) _ (by fun_prop) fun z _ =>
      ((hasDerivAt_pow 3 z).const_mul (-(1 / 48))).congr_deriv (by push_cast; ring)]
  ring

/-- The Baker–Akhiezer function of the Airy curve at its pole, at the point `z = 1/w`, is
`e^{-(2/3) N z³} (-2z)^{-1/2} (1 - 5/(48 N z³) + O(N⁻²))`. Up to a constant factor this is the
expansion of the Airy function, the solution of `ψ'' = N² x ψ` that decays for `x = z² → +∞`
(`ComplementaryLemmas.Airy.airyEquation_iff`). -/
theorem bakerAkhiezer_airy {w : ℂ} (hw : w ≠ 0) :
    ∃ (c : ℂ) (f : PowerSeries ℂ), c ^ 2 = (-2 * w⁻¹)⁻¹ ∧ PowerSeries.coeff 0 f = 1 ∧
      PowerSeries.coeff 1 f = -(5 / 48) * w ^ 3 ∧
      airyPoleChart.bakerAkhiezer airyPoleCorrelators airyPole (seg mem_airyPoleChart 0 w)
        (Path.refl _) = AddMonoidAlgebra.single (-(2 / 3 * w⁻¹ ^ 3)) (c • f) := by
  have hx : deriv airyPoleChart.x w = -2 * w⁻¹ ^ 3 := by
    refine HasDerivAt.deriv (((hasDerivAt_inv hw).pow 2).congr_deriv ?_)
    push_cast
    ring
  have hx0 : deriv airyPoleChart.x w ≠ 0 := hx ▸ mul_ne_zero (by norm_num)
    (pow_ne_zero 3 (inv_ne_zero hw))
  refine ⟨(w * Complex.exp (Complex.log (deriv airyPoleChart.x w) / 2))⁻¹, _, ?_,
    coeff_zero_quantumCorrection _ _, coeff_one_quantumCorrection_airy mem_airyPoleChart
      airyPoleCorrelators_zero_three airyPoleCorrelators_one_one w, ?_⟩
  · rw [inv_pow, mul_pow, ← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log hx0, hx]
    field_simp
  · show AddMonoidAlgebra.single _ _ = _
    have hr : airyPoleChart.sqrtDxRatio (Path.refl ⟨w, mem_airyPoleChart w⟩) = 1 := by
      rw [sqrtDxRatio, pathIntegral_refl, zero_div, Complex.exp_zero]
    have hreg : pathIntegral (seg mem_airyPoleChart 0 w) (airyPoleChart.regularizedForm
        airyPole.localParam airyPole.potential airyPole.temperature) = 0 :=
      pathIntegral_seg_eq_zero mem_airyPoleChart hw fun p => regularizedForm_airyPole
    have hp : airyPoleChart.primeForm w airyPole.point = w := sub_zero w
    rw [pathIntegral_refl, hr, hreg]
    dsimp only
    rw [hp]
    simp

end Airy

theorem meromorphicOn_gauss_x : MeromorphicOn (fun p : ℂ => p + p⁻¹) Set.univ :=
  fun z _ => (MeromorphicAt.id z).add (MeromorphicAt.id z).inv

theorem meromorphicOn_gauss_ydx :
    MeromorphicOn (fun p : ℂ => (p - p⁻¹) / 2 * (1 - (p ^ 2)⁻¹)) Set.univ :=
  fun z _ => (((MeromorphicAt.id z).sub (MeromorphicAt.id z).inv).div
    (MeromorphicAt.const 2 z)).mul ((MeromorphicAt.const 1 z).sub ((MeromorphicAt.id z).pow 2).inv)

/-- The Gaussian one-cut curve `y² = x²/4 - 1` (Eynard–Orantin §10.1.2) in its global coordinate
`z` on `U = ℂ`: `x = z + 1/z`, `y dx = ½ (z - 1/z)(1 - 1/z²) dz`, prime form `e(p, q) = p - q`
(the sphere's). Two simple branch points `z = ±1`; `y dx` has its poles at `z = 0` and `z = ∞`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1, Eq. (9-1),
on the curve of §10.1.2, Eqs. (10-10)–(10-12). -/
def gaussChart : SpectralCurveChart where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  isSimplyConnected_domain := isSimplyConnected_univ
  x p := p + p⁻¹
  meromorphicOn_x := meromorphicOn_gauss_x
  ydx p := (p - p⁻¹) / 2 * (1 - (p ^ 2)⁻¹)
  meromorphicOn_ydx := meromorphicOn_gauss_ydx
  primeForm p q := p - q
  analyticOnNhd_primeForm _ _ := analyticOnNhd_id.sub analyticOnNhd_const
  primeForm_swap p _ q _ := (neg_sub p q).symm
  primeForm_eq_zero_iff _ _ _ _ := sub_eq_zero
  hasDerivAt_primeForm q _ := (hasDerivAt_id' q).sub_const q

theorem mem_gaussChart (z : ℂ) : z ∈ gaussChart.domain := Set.mem_univ z

@[simp] theorem gaussChart_x : gaussChart.x = fun p => p + p⁻¹ := rfl

@[simp] theorem gaussChart_ydx :
    gaussChart.ydx = fun p => (p - p⁻¹) / 2 * (1 - (p ^ 2)⁻¹) := rfl

theorem hasDerivAt_gauss_x {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun p : ℂ => p + p⁻¹) (1 - (z ^ 2)⁻¹) z :=
  ((hasDerivAt_id' z).add (hasDerivAt_inv hz)).congr_deriv (by ring)

/-- `y dx = y · dx` with `y = (z - 1/z)/2`, off the pole `z = 0`. -/
theorem gaussChart_ydx_eq {z : ℂ} (hz : z ≠ 0) :
    gaussChart.ydx z = (z - z⁻¹) / 2 * deriv gaussChart.x z := by
  rw [gaussChart_x, (hasDerivAt_gauss_x hz).deriv]; rfl

/-- The two branch points: `dx = (1 - 1/z²) dz` vanishes exactly at `z = ±1` (off the pole `0`). -/
theorem gaussChart_deriv_x_eq_zero_iff {z : ℂ} (hz : z ≠ 0) :
    deriv gaussChart.x z = 0 ↔ z = 1 ∨ z = -1 := by
  rw [gaussChart_x, (hasDerivAt_gauss_x hz).deriv]
  constructor
  · intro h
    have h2 : z ^ 2 = 1 := inv_eq_one.1 (sub_eq_zero.1 h).symm
    rwa [sq, mul_self_eq_one_iff] at h2
  · rintro (rfl | rfl) <;> norm_num

/-- `ζ_α = 1/x = z/(1 + z²)`: the source's local parameter `x^{-1/d_α}` (`d_α = 1`) at the pole
`α = 0` of `x`, so that `z_α = 1/ζ_α = x`. -/
def gaussLocalParam (z : ℂ) : ℂ := z / (1 + z ^ 2)

theorem analyticAt_gaussLocalParam : AnalyticAt ℂ gaussLocalParam 0 :=
  analyticAt_id.div (analyticAt_const.add (analyticAt_id.pow 2)) (by norm_num)

theorem gaussLocalParam_zero : gaussLocalParam 0 = 0 := by simp [gaussLocalParam]

theorem hasDerivAt_gaussLocalParam {z : ℂ} (hz : 1 + z ^ 2 ≠ 0) :
    HasDerivAt gaussLocalParam ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
  refine ((hasDerivAt_id' z).div ((hasDerivAt_pow 2 z).const_add 1) hz).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
  ring

/-- `P = -X²/4`: the potential `V_α = P(z_α) = -x²/4`. -/
def gaussPotential : ℂ[X] := C (-(1 / 4 : ℂ)) * X ^ 2

theorem coeff_gaussPotential_zero : gaussPotential.coeff 0 = 0 := by
  simp [gaussPotential, coeff_X_pow]

theorem eval_gaussPotential (w : ℂ) : gaussPotential.eval w = -(1 / 4) * (w * w) := by
  rw [gaussPotential, eval_mul, eval_C, eval_pow, eval_X, sq]

/-- `V_α(q) = -(q + 1/q)²/4`, i.e. `-x²/4`, at a point `q ≠ 0` with `1 + q² ≠ 0`: there
`ζ_α(q) = q/(1 + q²)` is a non-zero number and `z_α(q) = 1/ζ_α(q) = x(q)`. (At `q = 0` and at
`1 + q² = 0` the two sides also agree, by the convention `0⁻¹ = 0`: no row rests on that.) -/
theorem eval_gaussPotential_inv_localParam {q : ℂ} (hq : q ≠ 0) (hq' : 1 + q ^ 2 ≠ 0) :
    gaussPotential.eval (gaussLocalParam q)⁻¹ = -(1 / 4) * ((q + q⁻¹) * (q + q⁻¹)) := by
  have h1 : gaussLocalParam q * (q + q⁻¹) = 1 := by
    rw [gaussLocalParam, div_mul_eq_mul_div, div_eq_one_iff_eq hq', mul_add,
      mul_inv_cancel₀ hq]
    ring
  rw [eval_gaussPotential, inv_eq_of_mul_eq_one_right h1]

/-- `y dx - dV_α + t_α dz_α/z_α` with `V_α = -x²/4`, `t_α = -1` is `z(z² - 1)/(1 + z²) dz` off
`z = 0`: holomorphic at the pole `α = 0`. -/
theorem regularizedForm_gauss {p : ℂ} (hp : p ≠ 0) (hp' : 1 + p ^ 2 ≠ 0) :
    gaussChart.regularizedForm gaussLocalParam gaussPotential (-1) p =
      p * (p ^ 2 - 1) / (1 + p ^ 2) := by
  have hd : HasDerivAt (fun q : ℂ => -(1 / 4) * ((q + q⁻¹) * (q + q⁻¹)))
      (-(1 / 2) * (p + p⁻¹) * (1 - (p ^ 2)⁻¹)) p := by
    have h1 := (hasDerivAt_id' p).add (hasDerivAt_inv hp)
    refine ((h1.mul h1).const_mul (-(1 / 4 : ℂ))).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hev : (fun q => gaussPotential.eval (gaussLocalParam q)⁻¹) =ᶠ[𝓝 p]
      fun q => -(1 / 4) * ((q + q⁻¹) * (q + q⁻¹)) := by
    have h1 : {q : ℂ | q ≠ 0} ∈ 𝓝 p := isOpen_ne.mem_nhds hp
    have h2 : {q : ℂ | 1 + q ^ 2 ≠ 0} ∈ 𝓝 p :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hp'
    filter_upwards [h1, h2] with q hq hq'
    exact eval_gaussPotential_inv_localParam hq hq'
  simp only [regularizedForm, gaussChart_ydx]
  rw [hev.deriv_eq, hd.deriv, (hasDerivAt_gaussLocalParam hp').deriv, gaussLocalParam]
  field_simp
  ring

theorem analyticAt_gaussRegular :
    AnalyticAt ℂ (fun p : ℂ => p * (p ^ 2 - 1) / (1 + p ^ 2)) 0 :=
  (analyticAt_id.mul ((analyticAt_id.pow 2).sub analyticAt_const)).div
    (analyticAt_const.add (analyticAt_id.pow 2)) (by norm_num)

/-- The pole `α = 0` of `y dx` on the Gaussian curve: `ζ_α = 1/x`, `V_α = -x²/4` (`P = -X²/4`),
`t_α = -1` (`= Res_{z=0} y dx = -Res_{z=0} dz/z`): `y dx - dV_α + t_α dz_α/z_α` is
`z(z² - 1)/(1 + z²) dz`, holomorphic at `0` (`regularizedForm_gauss`). The other pole `z = ∞`
of `y dx` is the same datum in the coordinate `1/z`, which fixes `x = z + 1/z`; the genuine pole
of a curve with two branch points, against `testPole`/`flatPole` on `x = z`.
See more: Eynard–Orantin, Invariants of algebraic curves and topological expansion, §9.1,
Eqs. (9-5), (9-6), on the Gaussian curve of §10.1.2. -/
def gaussPole : gaussChart.PoleData where
  point := ⟨0, Set.mem_univ 0⟩
  localParam := gaussLocalParam
  analyticAt_localParam := analyticAt_gaussLocalParam
  localParam_point := gaussLocalParam_zero
  deriv_localParam_ne_zero := by
    show deriv gaussLocalParam 0 ≠ 0
    rw [(hasDerivAt_gaussLocalParam (z := 0) (by norm_num)).deriv]
    norm_num
  potential := gaussPotential
  coeff_potential_zero := coeff_gaussPotential_zero
  temperature := -1
  regular := ⟨fun p => p * (p ^ 2 - 1) / (1 + p ^ 2), analyticAt_gaussRegular, by
    have h0 : {p : ℂ | 1 + p ^ 2 ≠ 0} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds (by simp)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds h0, self_mem_nhdsWithin]
      with p hp' (hp : p ≠ 0)
    exact regularizedForm_gauss hp hp'⟩

theorem gaussPole_temperature : gaussPole.temperature = -1 := rfl

theorem gaussPole_point : (gaussPole.point : ℂ) = 0 := rfl

/-- A pole datum with `t_α ≠ 0` exists: the pole `α = 0` of `y dx` on the Gaussian curve has
`t_α = -1` (`gaussPole`). Catches a `PoleData` that only admits poles without the factor
`z_α^{N t_α}` (`t_α = 0`), which the source does not impose.
Catalogue: qt-def-baker-akhiezer-function. -/
theorem exists_poleData_temperature_eq_neg_one :
    ∃ α : gaussChart.PoleData, (α.point : ℂ) = 0 ∧ α.temperature = -1 :=
  ⟨gaussPole, rfl, rfl⟩

/-- The fundamental domain of the Airy curve in its global coordinate contains the branch point
`z = 0` (`dx = 2z dz` vanishes there). In the source (Eynard–Orantin, p. 45) `ξ`, `η` range
over a domain that contains such points. The library's `formalKernel` is NOT the source's kernel
at such a point. With `η` a zero of `dx` its value is `0`, and on a path along which `x''/x'` is
not integrable `sqrtDxRatio` is `1`. Both are conventions (`formalKernel_of_deriv_x_eq_zero`,
`sqrtDxRatio_of_not_curveIntegrable`). Catches a `FundamentalChart` that excludes the branch
points of `x` from `U`.
Catalogue: qt-def-formal-kernel-k-n. -/
theorem exists_fundamentalChart_deriv_x_eq_zero :
    ∃ F : airyCurve.FundamentalChart 0, ∃ z ∈ F.domain,
      deriv (airyCurve.x ∘ F.embedding) z = 0 :=
  ⟨airyChart, 0, Set.mem_univ 0, by
    show deriv (fun p : ℂ => p ^ 2) 0 = 0
    rw [deriv_sq, mul_zero]⟩

/-- OUTSIDE THE REGIME. On the diagonal `ξ = η` the kernel is `0` for every path and every `W`.
This value is a convention of the library and is not the source's formula there (p. 45). -/
theorem formalKernel_diag (C : SpectralCurveChart) (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ)
    {ξ η : C.domain} (γ : Path η ξ) (h : ξ = η) : C.formalKernel W γ = 0 := by
  have h0 : C.primeForm ξ η = 0 :=
    (C.primeForm_eq_zero_iff ξ ξ.2 η η.2).2 (congrArg Subtype.val h)
  simp [formalKernel, h0]

/-- OUTSIDE THE REGIME. When `η` is a zero of `dx` the kernel is `0` for every `ξ`, every path
and every `W`. This value is a convention of the library and is not the source's formula there
(p. 45). -/
theorem formalKernel_of_deriv_x_eq_zero (C : SpectralCurveChart)
    (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ) {ξ η : C.domain} (γ : Path η ξ)
    (h : deriv C.x η = 0) : C.formalKernel W γ = 0 := by
  simp [formalKernel, h]

/-- OUTSIDE THE REGIME. On a path along which `x''/x'` is not integrable, `sqrtDxRatio` is `1`:
the integral of a non-integrable function is `0`. -/
theorem sqrtDxRatio_of_not_curveIntegrable (C : SpectralCurveChart) {a b : C.domain}
    (γ : Path a b)
    (h : ¬ CurveIntegrable
      (fun p => (deriv (deriv C.x) p / deriv C.x p) • ContinuousLinearMap.id ℂ ℂ)
      (γ.map continuous_subtype_val)) :
    C.sqrtDxRatio γ = 1 := by
  have h0 : pathIntegral γ (fun p => deriv (deriv C.x) p / deriv C.x p) = 0 := by
    rw [pathIntegral, curveIntegral_def]
    exact intervalIntegral.integral_undef h
  rw [sqrtDxRatio, h0, zero_div, Complex.exp_zero]

/-- OUTSIDE THE REGIME. At `ξ = α` the Baker–Akhiezer function is `0` for every base point,
every pair of paths and every `W`; the printed function has the factor `1/E(ξ, α)`. -/
theorem bakerAkhiezer_at_pole (C : SpectralCurveChart) (W : ℕ → (l : ℕ) → (Fin l → ℂ) → ℂ)
    (α : C.PoleData) {o : C.domain} (γ₀ : Path α.point o) (γ : Path o α.point) :
    C.bakerAkhiezer W α γ₀ γ = 0 := by
  have h0 : C.primeForm α.point α.point = 0 :=
    (C.primeForm_eq_zero_iff α.point α.point.2 α.point α.point.2).2 rfl
  simp [bakerAkhiezer, h0]

/-- OUTSIDE THE REGIME. At the base point `o = α` the terms `V_α(o) - t_α ln z_α(o)` of the
exponent of `bakerAkhiezer` are `0`; the printed terms have no value there. -/
theorem bakerAkhiezer_base_terms_at_pole (C : SpectralCurveChart) (α : C.PoleData) :
    α.potential.eval (α.localParam α.point)⁻¹ -
      α.temperature * Complex.log (α.localParam α.point)⁻¹ = 0 := by
  rw [α.localParam_point, inv_zero, ← coeff_zero_eq_eval_zero, α.coeff_potential_zero,
    Complex.log_zero, mul_zero, sub_zero]

end TopologicalRecursion.Sanity
