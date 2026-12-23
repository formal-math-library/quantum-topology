/-
Maps on the manifold from operators on coefficient families in coordinates.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CoefficientParseval
import Canon.Lemmas.Analysis.EllipticTorus.SmoothFamily
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartDensity
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ComplexValues
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Density

/-!
# Maps in coordinates

An operator on coefficient families gives a map on real functions on the manifold: read the
argument in the coordinates with a weight, apply the operator, and put the real part of the
series back with another weight.  The map keeps smooth families and lives over the supports of
the weights, its transpose comes from the adjoint operator, and a smoothing operator gives the
integral operator of a smooth kernel.

## Main definitions

* `BVTheory.CubeChart.reading`: the weighted reading in coordinates.
* `BVTheory.CubeChart.coordinateMap`: the map.
* `BVTheory.CubeChart.coordinateKernel`: its kernel for a smoothing operator.

## Main results

* `BVTheory.CubeChart.contMDiff_coordinateMap_family`: smooth families.
* `BVTheory.CubeChart.integral_coordinateMap_transpose`: the transpose.
* `BVTheory.CubeChart.coordinateMap_eq_integral`: the kernel.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter EllipticTorus

noncomputable section

universe u

namespace BVTheory

namespace CubeChart

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (e : CubeChart n M) {N : ℕ}

/-- The argument in coordinates, times a weight, with complex values. -/
def reading (b : (Fin n → ℝ) → ℝ) (u : M → Fin N → ℝ) (y : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  b y • complexVec (u (e.param y))

/-- The map of the operator `G` between the weights `a` and `b`. -/
def coordinateMap (a b : (Fin n → ℝ) → ℝ)
    (G : ((Fin n → ℤ) → EuclideanSpace ℂ (Fin N)) → (Fin n → ℤ) → EuclideanSpace ℂ (Fin N))
    (u : M → Fin N → ℝ) : M → Fin N → ℝ :=
  e.source.indicator fun x =>
    a (e.coord x) • reVec (fourierSeries (G (EllipticTorus.coeff (e.reading b u))) (e.coord x))

/-- The set of the points with coordinates in the support of a weight. -/
def carrier (a : (Fin n → ℝ) → ℝ) : Set M := e.param '' tsupport a

variable {a b : (Fin n → ℝ) → ℝ}
  {G : ((Fin n → ℤ) → EuclideanSpace ℂ (Fin N)) → (Fin n → ℤ) → EuclideanSpace ℂ (Fin N)} {d : ℤ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- A test function of the cube has compact support. -/
theorem hasCompactSupport_of_isTest (ha : IsTest a) : HasCompactSupport a :=
  (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport a)
    fun _ hx => ⟨fun i => (ha.2 hx i (mem_univ i)).1.le, fun i => (ha.2 hx i (mem_univ i)).2.le⟩

/-- The carrier of a test weight is compact. -/
theorem isCompact_carrier (ha : IsTest a) : IsCompact (e.carrier a) :=
  (hasCompactSupport_of_isTest ha).isCompact.image e.contMDiff_param.continuous

/-- The carrier of a weight supported in the target lies in the source. -/
theorem carrier_subset (hat : tsupport a ⊆ e.target) : e.carrier a ⊆ e.source :=
  image_subset_iff.2 fun z hz => e.param_mem z (hat hz)

/-- Off the carrier the weight vanishes. -/
theorem weight_eq_zero {x : M} (hx : x ∈ e.source) (hxa : x ∉ e.carrier a) :
    a (e.coord x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hxa ⟨_, h, e.param_coord x hx⟩

/-- Off the carrier the map vanishes. -/
theorem coordinateMap_eq_zero (u : M → Fin N → ℝ) {x : M} (hx : x ∉ e.carrier a) :
    e.coordinateMap a b G u x = 0 := by
  by_cases hxs : x ∈ e.source
  · rw [coordinateMap, indicator_of_mem hxs, e.weight_eq_zero hxs hx, zero_smul]
  · rw [coordinateMap, indicator_of_notMem hxs]

/-- A function smooth on the target, times a weight, is smooth. -/
theorem contDiff_weight_smul (ha : IsTest a) (hat : tsupport a ⊆ e.target) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (Fin n → ℝ) → F}
    (hg : ContDiffOn ℝ ∞ g e.target) : ContDiff ℝ ∞ fun z => a z • g z :=
  contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport a
    · exact ha.1.contDiffAt.smul (hg.contDiffAt (e.isOpen_target.mem_nhds (hat hz)))
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hz).mono fun w hw => by simp [hw])

/-- A weight times a function smooth on the target is a test weight. -/
theorem isTest_mul_weight (ha : IsTest a) (hat : tsupport a ⊆ e.target) {w : (Fin n → ℝ) → ℝ}
    (hw : ContDiffOn ℝ ∞ w e.target) :
    IsTest (fun z => a z * w z) ∧ tsupport (fun z => a z * w z) ⊆ tsupport a :=
  ⟨⟨e.contDiff_weight_smul ha hat hw, tsupport_mul_subset_left.trans ha.2⟩,
    tsupport_mul_subset_left⟩

/-- A weight over a function positive and smooth on the target is a test weight. -/
theorem isTest_div_weight (hb : IsTest b) (hbt : tsupport b ⊆ e.target) {w : (Fin n → ℝ) → ℝ}
    (hw : ContDiffOn ℝ ∞ w e.target) (hpos : ∀ z ∈ e.target, 0 < w z) :
    IsTest (fun z => b z / w z) ∧ tsupport (fun z => b z / w z) ⊆ tsupport b := by
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    e.isTest_mul_weight hb hbt (hw.inv fun z hz => (hpos z hz).ne')

/-- The reading of a smooth map is smooth. -/
theorem contDiff_reading (hb : IsTest b) {u : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) : ContDiff ℝ ∞ (e.reading b u) :=
  hb.1.smul (complexVec.contDiff.comp (contMDiff_iff_contDiff.1 (hu.comp e.contMDiff_param)))

/-- The reading lives in the support of the weight. -/
theorem tsupport_reading_subset (u : M → Fin N → ℝ) :
    tsupport (e.reading b u) ⊆ tsupport b :=
  tsupport_smul_subset_left b fun y => complexVec (u (e.param y))

/-- The coefficients of the reading have all norms finite. -/
theorem sobNorm_reading_ne_top (hb : IsTest b) {u : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (s : ℤ) :
    sobNorm s (EllipticTorus.coeff (e.reading b u)) ≠ ⊤ :=
  sobNorm_coeff_ne_top_of_tsupport s ((e.tsupport_reading_subset u).trans hb.2)
    (e.contDiff_reading hb hu)

/-- The map is additive. -/
theorem coordinateMap_add (hG : IsOfOrder d G) (hb : IsTest b) {u v : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) :
    e.coordinateMap a b G (u + v) = e.coordinateMap a b G u + e.coordinateMap a b G v := by
  have er : e.reading b (u + v) = e.reading b u + e.reading b v := funext fun y => by
    simp [reading]
  rw [coordinateMap, coordinateMap, coordinateMap, ← indicator_add']
  refine indicator_congr fun x _ => ?_
  rw [er, coeff_add (integrableOn_unitCube (e.contDiff_reading hb hu).continuous)
    (integrableOn_unitCube (e.contDiff_reading hb hv).continuous),
    hG.map_add _ _ ⟨0, e.sobNorm_reading_ne_top hb hu 0⟩ ⟨0, e.sobNorm_reading_ne_top hb hv 0⟩]
  simp only [Pi.add_apply, fourierSeries, smul_add]
  rw [(summable_character_smul (hG.kerNorm_ne_top (e.sobNorm_reading_ne_top hb hu) 0) _).tsum_add
    (summable_character_smul (hG.kerNorm_ne_top (e.sobNorm_reading_ne_top hb hv) 0) _),
    map_add, smul_add]

/-- The map commutes with real scalars. -/
theorem coordinateMap_smul (hG : IsOfOrder d G) (hb : IsTest b) (c : ℝ) {u : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) :
    e.coordinateMap a b G (c • u) = c • e.coordinateMap a b G u := by
  have er : e.reading b (c • u) = (c : ℂ) • e.reading b u := funext fun y => by
    simp only [reading, Pi.smul_apply, map_smul, Complex.coe_smul, smul_comm c]
  funext x
  by_cases hx : x ∈ e.source
  · simp only [coordinateMap, Pi.smul_apply, indicator_of_mem hx]
    rw [er, coeff_const_smul, hG.map_smul _ _ ⟨0, e.sobNorm_reading_ne_top hb hu 0⟩]
    simp only [fourierSeries, Pi.smul_apply, smul_comm _ (c : ℂ)]
    rw [Summable.tsum_const_smul _ (summable_character_smul
      (hG.kerNorm_ne_top (e.sobNorm_reading_ne_top hb hu) 0) _), Complex.coe_smul, map_smul,
      smul_comm]
  · simp [coordinateMap, hx]

/-- An argument that vanishes on the carrier of the inner weight is sent to zero. -/
theorem coordinateMap_eq_zero_of_eqOn (hG : IsOfOrder d G) {u : M → Fin N → ℝ}
    (h : ∀ y ∈ e.carrier b, u y = 0) : e.coordinateMap a b G u = 0 := by
  have er : e.reading b u = 0 := funext fun y => by
    by_cases hy : y ∈ tsupport b
    · simp [reading, h _ (mem_image_of_mem _ hy)]
    · simp [reading, image_eq_zero_of_notMem_tsupport hy]
  funext x
  by_cases hx : x ∈ e.source
  · rw [coordinateMap, indicator_of_mem hx, er, coeff_zero, hG.map_zero]
    simp [fourierSeries]
  · rw [coordinateMap, indicator_of_notMem hx]
    rfl

/-- **Smooth families go to smooth families.** -/
theorem contMDiff_coordinateMap_family [T2Space M] (hG : IsOfOrder d G) (ha : IsTest a)
    (hat : tsupport a ⊆ e.target) (hb : IsTest b) {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → M → Fin N → ℝ}
    (hΦ : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin N → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × M => Φ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin N → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × M => e.coordinateMap a b G (Φ q.1) q.2 := by
  have hf : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) =>
      e.reading b (Φ p.1) p.2 := by
    have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)) 𝓘(ℝ, Fin N → ℝ) ∞
        (fun p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) => Φ p.1 (e.param p.2)) :=
      hΦ.comp (f := fun p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) => (p.1, e.param p.2))
        (contDiff_fst.contMDiff.prodMk (e.contMDiff_param.comp contDiff_snd.contMDiff))
    exact (hb.1.comp contDiff_snd).smul (complexVec.contDiff.comp (contMDiff_iff_contDiff.1 h))
  have hF := hG.contDiff_family (P := EuclideanSpace ℝ (Fin m)) hf (isClosed_tsupport b) hb.2
    fun t y hy => by simp [reading, image_eq_zero_of_notMem_tsupport hy]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ e.source
  · have hG' : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin m) × (Fin n → ℝ) =>
        a p.2 • reVec (fourierSeries (G (EllipticTorus.coeff (e.reading b (Φ p.1)))) p.2) :=
      (ha.1.comp contDiff_snd).smul (reVec.contDiff.comp hF)
    have hc : ContMDiffAt ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × (Fin n → ℝ)) ∞
        (fun q : EuclideanSpace ℝ (Fin m) × M => (q.1, e.coord q.2)) (t, x) :=
      contMDiffAt_fst.prodMk_space ((e.contMDiffOn_coord.contMDiffAt
        (e.isOpen_source.mem_nhds hx)).comp (t, x) contMDiffAt_snd)
    refine (hG'.contMDiff.contMDiffAt.comp (t, x) hc).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (e.isOpen_source.eventually_mem hx)] with q hq
    simp [coordinateMap, hq]
  · refine (contMDiffAt_const (c := (0 : Fin N → ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((e.isCompact_carrier ha).isClosed.isOpen_compl
      |>.eventually_mem fun h => hx (e.carrier_subset hat h))] with q hq
    exact e.coordinateMap_eq_zero _ hq

/-- Smooth maps go to smooth maps. -/
theorem contMDiff_coordinateMap [T2Space M] (hG : IsOfOrder d G) (ha : IsTest a)
    (hat : tsupport a ⊆ e.target) (hb : IsTest b) {u : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ (e.coordinateMap a b G u) :=
  (e.contMDiff_coordinateMap_family hG ha hat hb (m := 0) (Φ := fun _ => u)
    (hu.comp contMDiff_snd)).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

section Integral

variable [T2Space M] [MeasurableSpace M] {μ : Measure M}

omit [T2Space M] in
/-- The integral of a function that vanishes off the carrier, on the cube. -/
theorem integral_eq_unitCube {w : (Fin n → ℝ) → ℝ}
    (hint : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    (hat : tsupport a ⊆ e.target) {g : M → ℝ} (hg : Continuous g)
    (h0 : ∀ x, x ∉ e.carrier a → g x = 0) {f : (Fin n → ℝ) → ℝ}
    (hfg : ∀ z ∈ e.target, w z * g (e.param z) = f z) (hf0 : ∀ z ∉ e.target, f z = 0) :
    ∫ x, g x ∂μ = ∫ z in unitCube (Fin n), f z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => h0 x fun h => hx (e.carrier_subset hat h)), hint g hg,
    setIntegral_congr_fun e.isOpen_target.measurableSet hfg,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => hf0 z fun h => hz ?_).symm
  exact fun i _ => Ioo_subset_Ioc_self (e.target_subset h i (mem_univ i))

/-- The pairing of the map with a smooth map, on coefficients. -/
theorem integral_coordinateMap_mul {w : (Fin n → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w e.target)
    (hint : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    (hG : IsOfOrder d G) (ha : IsTest a) (hat : tsupport a ⊆ e.target) (hb : IsTest b)
    {u v : M → Fin N → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) :
    ∫ x, ∑ c, e.coordinateMap a b G u x c * v x c ∂μ =
      (coeffInner (G (EllipticTorus.coeff (e.reading b u)))
        (EllipticTorus.coeff (e.reading (fun z => a z * w z) v))).re := by
  set cu := EllipticTorus.coeff (e.reading b u)
  have hk := hG.kerNorm_ne_top (e.sobNorm_reading_ne_top hb hu)
  have hh : Continuous (e.reading (fun z => a z * w z) v) :=
    ((e.contDiff_weight_smul ha hat hw).smul (complexVec.contDiff.comp
      (contMDiff_iff_contDiff.1 (hv.comp e.contMDiff_param)))).continuous
  have hi : Integrable (fun y => ⟪fourierSeries (G cu) y,
      e.reading (fun z => a z * w z) v y⟫_ℂ) (volume.restrict (unitCube (Fin n))) :=
    integrableOn_unitCube ((continuous_fourierSeries (hk 0)).inner hh)
  rw [← integral_inner_fourierSeries (hk 0) hh, ← RCLike.re_eq_complex_re, ← integral_re hi]
  have hcont : Continuous fun x => ∑ c, e.coordinateMap a b G u x c * v x c :=
    continuous_finsetSum _ fun c _ =>
      ((continuous_apply c).comp (e.contMDiff_coordinateMap hG ha hat hb hu).continuous).mul
        ((continuous_apply c).comp hv.continuous)
  refine e.integral_eq_unitCube hint hat hcont
    (fun x hx => by simp [e.coordinateMap_eq_zero u hx]) (fun z hz => ?_)
    fun z hz => by simp [reading, image_eq_zero_of_notMem_tsupport fun h => hz (hat h)]
  simp only [coordinateMap, indicator_of_mem (e.param_mem z hz), e.coord_param z hz]
  simp only [RCLike.re_to_complex, reading, PiLp.inner_apply, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [RCLike.inner_apply, Complex.real_smul, Complex.mul_re, cu]
  ring

/-- **The transpose** comes from the adjoint, with the weights exchanged. -/
theorem integral_coordinateMap_transpose {w : (Fin n → ℝ) → ℝ}
    (hw : ContDiffOn ℝ ∞ w e.target) (hpos : ∀ z ∈ e.target, 0 < w z)
    (hint : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    (hG : IsOfOrder d G) (ha : IsTest a) (hat : tsupport a ⊆ e.target) (hb : IsTest b)
    (hbt : tsupport b ⊆ e.target) {u v : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v) :
    ∫ x, ∑ c, e.coordinateMap a b G u x c * v x c ∂μ =
      ∫ x, ∑ c, u x c * e.coordinateMap (fun z => b z / w z) (fun z => a z * w z)
        (coeffAdjoint G) v x c ∂μ := by
  obtain ⟨ha', -⟩ := e.isTest_mul_weight ha hat hw
  obtain ⟨hb', hsub⟩ := e.isTest_div_weight hb hbt hw hpos
  have hA := hG.isOfOrder_coeffAdjoint
  have er : e.reading (fun z => b z / w z * w z) u = e.reading b u := funext fun z => by
    by_cases hz : z ∈ e.target
    · simp [reading, div_mul_cancel₀ _ (hpos z hz).ne']
    · simp [reading, image_eq_zero_of_notMem_tsupport fun h => hz (hbt h)]
  have hswap : ∀ c c' : (Fin n → ℤ) → EuclideanSpace ℂ (Fin N),
      (coeffInner c c').re = (coeffInner c' c).re := fun c c' => by
    rw [← Complex.conj_re (coeffInner c' c), coeffInner, coeffInner, Complex.conj_tsum]
    simp [inner_conj_symm]
  simp only [mul_comm (u _ _)]
  rw [e.integral_coordinateMap_mul hw hint hG ha hat hb hu hv,
    e.integral_coordinateMap_mul hw hint hA hb' (hsub.trans hbt) ha' hv hu, er,
    hG.coeffInner_coeffAdjoint (s := 0) (e.sobNorm_reading_ne_top hb hu _)
      (e.sobNorm_reading_ne_top ha' hv _), hswap]

/-- The kernel of the map of a smoothing operator. -/
def coordinateKernel (a b w : (Fin n → ℝ) → ℝ)
    (G : ((Fin n → ℤ) → EuclideanSpace ℂ (Fin N)) → (Fin n → ℤ) → EuclideanSpace ℂ (Fin N))
    (x y : M) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun c c' => (e.source ×ˢ e.source).indicator (fun p =>
    a (e.coord p.1) * (b (e.coord p.2) / w (e.coord p.2)) *
      reVec (smoothingKernel G (e.coord p.2, e.coord p.1) (complexVec (Pi.single c' 1))) c) (x, y)

omit [T2Space M] [MeasurableSpace M] in
/-- The kernel lives on the carriers. -/
theorem coordinateKernel_eq_zero {w : (Fin n → ℝ) → ℝ} {x y : M}
    (h : x ∉ e.carrier a ∨ y ∉ e.carrier b) : e.coordinateKernel a b w G x y = 0 := by
  ext c c'
  simp only [coordinateKernel, Matrix.of_apply, Matrix.zero_apply]
  refine indicator_apply_eq_zero.2 fun hp => ?_
  rcases h with h | h
  · simp [e.weight_eq_zero hp.1 h]
  · simp [e.weight_eq_zero hp.2 h]

omit [MeasurableSpace M] in
/-- The kernel is smooth. -/
theorem contMDiff_coordinateKernel {w : (Fin n → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w e.target)
    (hpos : ∀ z ∈ e.target, 0 < w z) (hG : IsSmoothing G) (ha : IsTest a)
    (hat : tsupport a ⊆ e.target) (hb : IsTest b) (hbt : tsupport b ⊆ e.target)
    (c c' : Fin N) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      fun p : M × M => e.coordinateKernel a b w G p.1 p.2 c c' := by
  have hbw : ContDiff ℝ ∞ fun z => b z / w z := (e.isTest_div_weight hb hbt hw hpos).1.1
  let L : (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) c).comp (reVec.comp ((ContinuousLinearMap.apply ℂ
      (EuclideanSpace ℂ (Fin N)) (complexVec (Pi.single c' 1))).restrictScalars ℝ))
  have hk : ContDiff ℝ ∞ fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      a q.1 * (b q.2 / w q.2) * L (smoothingKernel G (q.2, q.1)) :=
    ((ha.1.comp contDiff_fst).mul (hbw.comp contDiff_snd)).mul
      (L.contDiff.comp (hG.contDiff_smoothingKernel.comp (contDiff_snd.prodMk contDiff_fst)))
  rintro ⟨x, y⟩
  by_cases hp : x ∈ e.source ∧ y ∈ e.source
  · have hc : ContMDiffAt ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞
        (fun p : M × M => (e.coord p.1, e.coord p.2)) (x, y) :=
      ((e.contMDiffOn_coord.contMDiffAt (e.isOpen_source.mem_nhds hp.1)).comp (x, y)
        contMDiffAt_fst).prodMk_space ((e.contMDiffOn_coord.contMDiffAt
          (e.isOpen_source.mem_nhds hp.2)).comp (x, y) contMDiffAt_snd)
    refine (hk.contMDiff.contMDiffAt.comp (x, y) hc).congr_of_eventuallyEq ?_
    filter_upwards [(e.isOpen_source.prod e.isOpen_source).eventually_mem
      (show ((x, y) : M × M) ∈ e.source ×ˢ e.source from hp)] with q hq
    simp [coordinateKernel, indicator_of_mem hq, L]
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((e.isCompact_carrier ha).prod (e.isCompact_carrier hb)).isClosed.isOpen_compl
      |>.eventually_mem (x := (x, y)) fun h => hp ⟨e.carrier_subset hat h.1,
        e.carrier_subset hbt h.2⟩] with q hq
    rw [e.coordinateKernel_eq_zero (not_and_or.1 fun h => hq ⟨h.1, h.2⟩)]
    rfl

/-- **The map of a smoothing operator is an integral operator.** -/
theorem coordinateMap_eq_integral {w : (Fin n → ℝ) → ℝ} (hw : ContDiffOn ℝ ∞ w e.target)
    (hpos : ∀ z ∈ e.target, 0 < w z)
    (hint : ∀ g : M → ℝ, Continuous g →
      ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z))
    (hG : IsSmoothing G) (ha : IsTest a) (hat : tsupport a ⊆ e.target) (hb : IsTest b)
    (hbt : tsupport b ⊆ e.target) {u : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (x : M) (c : Fin N) :
    e.coordinateMap a b G u x c = ∫ y, ∑ c', e.coordinateKernel a b w G x y c c' * u y c' ∂μ := by
  by_cases hx : x ∈ e.source
  swap
  · have h0 : ∀ y, ((x, y) : M × M) ∉ e.source ×ˢ e.source := fun y h => hx h.1
    rw [coordinateMap, indicator_of_notMem hx]
    simp [coordinateKernel, indicator_of_notMem (h0 _)]
  let R : EuclideanSpace ℂ (Fin N) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) c).comp reVec
  have hSc : Continuous fun z => smoothingKernel G (z, e.coord x) :=
    hG.contDiff_smoothingKernel.continuous.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous fun y => ∑ c', e.coordinateKernel a b w G x y c c' * u y c' :=
    continuous_finsetSum _ fun c' _ =>
      (((e.contMDiff_coordinateKernel hw hpos hG ha hat hb hbt c c').comp
        (contMDiff_const.prodMk contMDiff_id)).continuous).mul
          ((continuous_apply c').comp hu.continuous)
  rw [coordinateMap, indicator_of_mem hx, hG.fourierSeries_eq_integral
    (e.contDiff_reading hb hu).continuous ⟨0, e.sobNorm_reading_ne_top hb hu 0⟩]
  have hsm : IntegrableOn (fun y => smoothingKernel G (y, e.coord x) (e.reading b u y))
      (unitCube (Fin n)) :=
    integrableOn_unitCube (hSc.clm_apply (e.contDiff_reading hb hu).continuous)
  show a (e.coord x) * R _ = _
  rw [← R.integral_comp_comm hsm, ← integral_const_mul]
  refine (e.integral_eq_unitCube hint hbt hcont
    (fun y hy => by simp [e.coordinateKernel_eq_zero (Or.inr hy)]) (fun z hz => ?_)
    fun z hz => by simp [reading, image_eq_zero_of_notMem_tsupport fun h => hz (hbt h)]).symm
  have hexp : complexVec (u (e.param z)) =
      ∑ c', u (e.param z) c' • complexVec (Pi.single c' 1) := by
    simp only [← map_smul, ← map_sum]
    exact congrArg complexVec (pi_eq_sum_univ' (u (e.param z)))
  simp only [coordinateKernel, Matrix.of_apply,
    indicator_of_mem (show ((x, e.param z) : M × M) ∈ e.source ×ˢ e.source from
      ⟨hx, e.param_mem z hz⟩), e.coord_param z hz, reading, hexp]
  simp only [ContinuousLinearMap.map_smul_of_tower, map_sum, map_smul, Finset.mul_sum,
    smul_eq_mul, R, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun c' _ => ?_
  field_simp [(hpos z hz).ne']

end Integral

end CubeChart

end BVTheory
