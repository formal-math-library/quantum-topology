/-
Tests of the solutions of the linearised equations in weighted spaces.
-/
import Canon.Gauge.NahmPole.KernelElement
import Canon.Gauge.NahmPole.KernelElement.Witnesses.FlatForms
import Canon.Lemmas.Gauge.NahmPole.HalfSpacePole
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.FurtherTheory.NahmPole.TransposePairing

/-!
# Tests of the solutions of the linearised equations in weighted spaces

* `integrableOn_transposedLinearization`: the integrals in the weak equation are integrals.
* `integral_transposedLinearization`: `Lᵗ` is the formal transpose of `L`, `∫ ⟨Lᵗ η, u⟩` is
  `∫ ⟨η, L u⟩` for test sections `η`; `transposedLinearization_curl` gives one of its values.
* `isKernelElement_iff_componentwise`: the weak equation holds against test sections exactly when it
  holds componentwise against test functions, that is in the sense of distributions.
* `isKernelElement_iff_linearization_eq_zero`: for components that are continuously
  differentiable where `y > 0` the weak equation is the equation `L (a, ϕ) = 0` at every point.
* `isKernelElement_zero`, `isKernelElement_smul_add`: the solutions form a real vector space.
* `ae_eq_zero_of_bot`: the values lie in the Lie algebra, so for the trivial group all vanish.
* `isKernelElement_dxZero_iff`: on the flat ball at zero fields `(dx⁰, 0)` is a solution in
  `y^λ L²` exactly for `λ < 1/2`.
* `exists_not_isKernelElement_bump`, `exists_not_isKernelElement_copy`: a bump is no solution, and
  neither are components that do not agree on an overlap.
* `transposedLinearization_pole`: at a pole the values of the fields enter.
* `exists_not_isKernelElement_gauge`: the gauge fixing equation is part of the condition.
* `exists_isKernelElement_weight`, `exists_not_isKernelElement_weight`, `exists_not_isKernelElement_values`,
  `exists_transposedLinearization_curl`: instances on some manifold of the weight, of the condition
  on the values and of the sign of the moved derivatives.
-/

noncomputable section

namespace KapustinWitten.KernelElementSanity

open Set MeasureTheory Filter Topology WeakEquation FurtherTheory.TransposePairing
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x))
  (F : Fields P) (𝒰 : Atlas P o) (lam : ℝ) (c : Fin 𝒰.size) [FiniteDimensional ℝ 𝔸]

/-- The integrands of the weak equation are integrable for square integrable `y^{-λ} ψ`: the
condition is about honest integrals. -/
theorem integrableOn_transposedLinearization {ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hψ : MemLp (fun z => z 3 ^ (-lam) • ψ z) 2 (volume.restrict (𝒰.region c)))
    {η : Coord → Target 𝔸 →L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ 𝒰.region c) :
    IntegrableOn (fun z => transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (ψ z))
      (𝒰.region c) :=
  integrableOn_pairing g F 𝒰 lam c hψ hη hc hs

variable [CompleteSpace 𝔸]

/-- **The formal transpose.**  For a test section `η` and a continuously differentiable pair `u`
the pairing of `Lᵗ η` with `u` has the same integral as the pairing of `η` with `L u`. -/
theorem integral_transposedLinearization {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hu : ContDiffOn ℝ 1 u (𝒰.region c)) {η : Coord → Target 𝔸 →L[ℝ] ℝ} (h1 : ContDiff ℝ ∞ η)
    (h2 : HasCompactSupport η) (h3 : tsupport η ⊆ 𝒰.region c) :
    ∫ z in 𝒰.region c, transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (u z) =
      ∫ z in 𝒰.region c, η z (linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => (u v).1) z, jet (fun v => (u v).2) z)) :=
  integral_pairing g F 𝒰 c hu h1 h2 h3

/-- **Distributional solutions.**  The weak equation holds against every test section exactly when
each component of it holds against every test function: `∫ (χ B ψ - ∑ ∂_μ (χ S^μ) ψ) = 0`. -/
theorem isKernelElement_iff_componentwise
    (ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    IsKernelElement g F 𝒰 lam ψ ↔
      (∀ c, MemLp (fun z => z 3 ^ (-lam) • ψ c z) 2 (volume.restrict (𝒰.region c))) ∧
      (∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), ψ c z ∈ fieldValues G) ∧
      (∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d → ∀ μ,
        (ψ c z).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).1 ν) ∧
        (ψ c z).2 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).2 ν)) ∧
      ∀ c, ∀ χ : Coord → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ 𝒰.region c →
        ∫ z in 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
            (((ψ c z).1, 0), ((ψ c z).2, 0)) -
          ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
            ((0, Pi.single μ (ψ c z).1), (0, Pi.single μ (ψ c z).2))) z (Pi.single μ 1)) = 0 := by
  refine ⟨fun h => ⟨h.1, h.2, h.3, fun c χ => integral_smul_transpose g F 𝒰 lam c h⟩, fun h =>
    ⟨h.1, h.2.1, h.2.2.1, fun c η h1 h2 h3 => ?_⟩⟩
  obtain ⟨n, C, θ, rfl, hθ⟩ := exists_sum_smul h1 h2 h3
  have hi := fun k => integrableOn_transpose g F 𝒰 lam c (h.1 c) (hθ k).1 (hθ k).2.1 (hθ k).2.2
  rw [setIntegral_congr_fun (𝒰.isOpen_region c).measurableSet fun z hz =>
      transpose_sum g F 𝒰 c C (fun k => (hθ k).1) hz (ψ c z),
    integral_finsetSum _ fun k _ => (C k).integrable_comp (hi k)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(C k).integral_comp_comm (hi k), h.2.2.2 c (θ k) (hθ k).1 (hθ k).2.1 (hθ k).2.2, map_zero]

/-- **The weak equation is the equation.**  For components continuously differentiable where
`y > 0` it says that `L (a, ϕ)` vanishes at every point of the interior. -/
theorem isKernelElement_iff_linearization_eq_zero
    {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hψ : ∀ c, MemLp (fun z => z 3 ^ (-lam) • ψ c z) 2 (volume.restrict (𝒰.region c)))
    (hG : ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), ψ c z ∈ fieldValues G)
    (hch : ∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d → ∀ μ,
      (ψ c z).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).1 ν) ∧
      (ψ c z).2 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).2 ν))
    (hC : ∀ c, ContDiffOn ℝ 1 (ψ c) (𝒰.region c)) :
    IsKernelElement g F 𝒰 lam ψ ↔ ∀ c, ∀ z ∈ 𝒰.region c,
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => (ψ c v).1) z, jet (fun v => (ψ c v).2) z) = 0 := by
  constructor
  · intro h c
    have hO := 𝒰.isOpen_region c
    have hcont : ContinuousOn (fun z => linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => (ψ c v).1) z, jet (fun v => (ψ c v).2) z)) (𝒰.region c) :=
      continuousOn_linearization_jet g F 𝒰 c (hC c)
    have h0 := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn hO.measurableSet) fun χ h1 h2 h3 => by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒰.region c) fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport fun hx' => hx (h3 hx')],
          ← integral_transpose g F 𝒰 c (hC c) h1 h2 h3]
        exact integral_smul_transpose g F 𝒰 lam c h h1 h2 h3
    exact fun z hz => Measure.eqOn_of_ae_eq ((ae_restrict_iff' hO.measurableSet).2 h0) hcont
      continuousOn_const (by rw [hO.interior_eq]; exact subset_closure) hz
  · intro h
    refine ⟨hψ, hG, hch, fun c η h1 h2 h3 => ?_⟩
    rw [integral_transposedLinearization g F 𝒰 c (hC c) h1 h2 h3]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    rw [h c z hz, map_zero]

omit [FiniteDimensional ℝ 𝔸] in
/-- The zero pair is a solution. -/
theorem isKernelElement_zero : IsKernelElement g F 𝒰 lam fun _ _ => 0 where
  memLp _ := by simp
  mem_fieldValues _ := Eventually.of_forall fun _ => zero_mem _
  change_eq c d := Eventually.of_forall fun z _ μ => by simp [Atlas.carry_zero]
  integral_eq_zero c η _ _ _ := by
    have h0 : ∀ z, transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z 0 = 0 := fun z => by
      simp only [transposedLinearization, linearization_zeroth, linearization_principal, map_zero,
        fderiv_fun_const, Pi.zero_apply, zero_apply, Finset.sum_const_zero, sub_zero]
    simp [h0]

/-- Linear combinations of solutions are solutions. -/
theorem isKernelElement_smul_add {ψ ψ' : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (h : IsKernelElement g F 𝒰 lam ψ) (h' : IsKernelElement g F 𝒰 lam ψ') (r : ℝ) :
    IsKernelElement g F 𝒰 lam fun c z => r • ψ c z + ψ' c z where
  memLp c := by
    have := ((h.memLp c).const_smul r).add (h'.memLp c)
    simp only [smul_add, smul_comm _ r]
    exact this
  mem_fieldValues c := by
    filter_upwards [h.mem_fieldValues c, h'.mem_fieldValues c] with z hz hz'
    exact add_mem (Submodule.smul_mem _ r hz) hz'
  change_eq c d := by
    filter_upwards [h.change_eq c d, h'.change_eq c d] with z hz hz' hd μ
    constructor
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, (hz hd μ).1,
        (hz' hd μ).1, Atlas.carry_add, Atlas.carry_smul, smul_add, Finset.sum_add_distrib,
        Finset.smul_sum, smul_comm r]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, (hz hd μ).2,
        (hz' hd μ).2, Atlas.carry_add, Atlas.carry_smul, smul_add, Finset.sum_add_distrib,
        Finset.smul_sum, smul_comm r]
  integral_eq_zero c η h1 h2 h3 := by
    have hz : EqOn (fun z => transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z
          (r • ψ c z + ψ' c z))
        (fun z => r • transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (ψ c z) +
          transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (ψ' c z)) (𝒰.region c) :=
      fun z hz => by
        obtain ⟨n, C, θ, rfl, hθ⟩ := exists_sum_smul h1 h2 h3
        simp only [transpose_sum g F 𝒰 c C (fun k => (hθ k).1) hz, linearization_zeroth,
          linearization_principal, fderiv_smul_principal g F 𝒰 c (hθ _).1 hz]
        simp only [map_add, map_sub, map_smul, map_sum, smul_add,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_eq_mul, mul_add, mul_sub,
          Finset.mul_sum, mul_left_comm r]
        abel
    rw [setIntegral_congr_fun (𝒰.isOpen_region c).measurableSet hz, integral_add,
      integral_smul, h.integral_eq_zero c η h1 h2 h3, h'.integral_eq_zero c η h1 h2 h3, smul_zero,
      add_zero]
    · exact (integrableOn_transposedLinearization g F 𝒰 lam c (h.memLp c) h1 h2 h3).smul r
    · exact integrableOn_transposedLinearization g F 𝒰 lam c (h'.memLp c) h1 h2 h3

omit [FiniteDimensional ℝ 𝔸] in
/-- For the trivial group the only solution is zero: the values lie in the Lie algebra. -/
theorem ae_eq_zero_of_bot {Q : Gauge.MatrixBundle.{w} (𝓡∂ 4) W (⊥ : Submonoid 𝔸)}
    {F' : Fields Q} {𝒱 : Atlas Q o} {ψ : Fin 𝒱.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (h : IsKernelElement g F' 𝒱 lam ψ) (c : Fin 𝒱.size) :
    ψ c =ᵐ[volume.restrict (𝒱.region c)] 0 := by
  filter_upwards [h.mem_fieldValues c] with z hz
  have hsp : Submodule.span ℝ (Gauge.lieAlgebra (⊥ : Submonoid 𝔸)) = ⊥ := by
    rw [show Gauge.lieAlgebra (⊥ : Submonoid 𝔸) = {0} from Gauge.lieAlgebra_bot_eq_singleton_zero]
    exact Submodule.span_singleton_eq_bot.2 rfl
  exact Prod.ext (funext fun ν => by simpa [hsp] using (hz ν).1)
    (funext fun ν => by simpa [hsp] using (hz ν).2)

section Ball

open BallModel EdgeSobolevSanity

variable (𝒱 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))

/-- At zero fields the transpose of `χ` times the covector that reads the component on `dy ∧ dx⁰`
takes the value `-∂_y χ` at the pair `(dx⁰, 0)`, for every metric: the derivatives have moved with a
minus sign. -/
theorem transposedLinearization_curl
    (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)) (e : Fin 𝒱.size) {χ : Coord → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {z : Coord} (hz : z ∈ 𝒱.region e) :
    transposedLinearization g' (zeroFields ⊤) (𝒱.chart e) (𝒱.triv e)
        (fun v => χ v • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → Fin 4 → ℝ) (ℝ × ℝ)))) z (Pi.single 0 1, 0) =
      -fderiv ℝ χ z (Pi.single 3 1) := by
  have h := fun μ : Fin 4 => fderiv_smul_linearization_apply g' (zeroFields ⊤) 𝒱 e hχ hz
    ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) μ (Pi.single μ 1) 3 0
  rw [transpose_smul g' (zeroFields ⊤) 𝒱 e _ hχ hz]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.proj_apply, Prod.fst_sub, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
    Prod.fst_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun μ _ => h μ]
  simp [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, starTwo,
    Fin.sum_univ_four]

/-- **An example.**  On the flat ball at zero fields `(dx⁰, 0)` is a solution in `y^λ L²` exactly
for `λ < 1/2`. -/
theorem isKernelElement_dxZero_iff :
    IsKernelElement euclideanMetric (zeroFields ⊤) 𝒱 lam (dxZero 𝒱) ↔ lam < 1 / 2 := by
  refine ⟨fun h => (memLp_dxZero_iff lam 𝒱).1 h.memLp, fun h => ?_⟩
  refine (isKernelElement_iff_linearization_eq_zero euclideanMetric (zeroFields ⊤) 𝒱 lam
    ((memLp_dxZero_iff lam 𝒱).2 h) (fun _ => Eventually.of_forall fun _ => mem_fieldValues_top _)
    (fun e d => ?_) (contDiffOn_dxZero 𝒱)).2 fun _ _ hz => linearization_dxZero 𝒱 hz
  filter_upwards [ae_restrict_mem (𝒱.isOpen_region e).measurableSet] with z hz hd μ
  exact dxZero_change 𝒱 e d hz hd μ

/-- A bump `b dx⁰` in one chart has all the properties of a solution but the equation, for every
metric and weight; the transposed expression detects it. -/
theorem exists_not_isKernelElement_bump
    (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)) :
    ∃ (𝒲 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      (∀ e, ContDiffOn ℝ 1 (ψ e) (𝒲.region e)) ∧
      (∀ e, MemLp (fun z => z 3 ^ (-lam) • ψ e z) 2 (volume.restrict (𝒲.region e))) ∧
      (∀ e, ∀ᵐ z ∂volume.restrict (𝒲.region e), ψ e z ∈ fieldValues ⊤) ∧
      (∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
        (ψ e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).1 ν) ∧
        (ψ e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).2 ν)) ∧
      ¬ IsKernelElement g' (zeroFields ⊤) 𝒲 lam ψ := by
  obtain ⟨𝒲, b, ψ, e₀, hb, hbc, hbs, ⟨z₀, hb₀⟩, hψ, hC, hM, hch⟩ := exists_bump lam
  refine ⟨𝒲, ψ, hC, hM, fun _ => Eventually.of_forall fun _ => mem_fieldValues_top _, hch,
    fun h => ?_⟩
  have hL := (isKernelElement_iff_linearization_eq_zero g' (zeroFields ⊤) 𝒲 lam hM
    (fun _ => Eventually.of_forall fun _ => mem_fieldValues_top _) hch hC).1 h
  obtain ⟨χ, hχ, hχc, hχs, hne⟩ := exists_integral_fderiv_mul_ne_zero hb hbc hbs hb₀
  refine hne (setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_)
  have h30 := congrArg (fun J : Target ℝ => J.1 3 0) (hL e₀ z hz)
  have hd : fderiv ℝ b z (Pi.single 3 1) = 0 := by
    simpa [linearization, jetLinearization, connectionIn_higgsIn_zeroFields, starTwo, jet, hψ]
      using h30
  simp [hd]

/-- Components that solve the equation in each chart but do not agree on an overlap are no
solution: on two copies of a chart, `(dx⁰, 0)` in one and zero in the other. -/
theorem exists_not_isKernelElement_copy :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o')
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      (∀ e, MemLp (fun z => z 3 ^ (-(-1 : ℝ)) • ψ e z) 2 (volume.restrict (𝒲.region e))) ∧
      (∀ e, ∀ᵐ z ∂volume.restrict (𝒲.region e), ψ e z ∈ fieldValues ⊤) ∧
      (∀ e η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ 𝒲.region e →
        ∫ z in 𝒲.region e, transposedLinearization g' F' (𝒲.chart e)
          (𝒲.triv e) η z (ψ e z) = 0) ∧
      ¬ IsKernelElement g' F' 𝒲 (-1) ψ := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, -, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒲 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    { size := n + 2
      chart := Fin.cons (φ 0) φ
      triv := Fin.cons (i 0) i
      core := Fin.cons (O 0) O
      isOrientedChart := Fin.cases (h1 0) h1
      source_subset := Fin.cases (h2 0) h2
      isOpen_core := Fin.cases (h3 0) h3
      isCompact_closure_core := Fin.cases (h4 0) h4
      closure_core_subset := Fin.cases (h5 0) h5
      exists_mem_core := fun x => (h6 x).imp' Fin.succ fun _ h => by simpa using h }
  have hk := (isKernelElement_dxZero_iff (-1) 𝒲).2 (by norm_num)
  set ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    fun e => if e = (0 : Fin (n + 2)) then dxZero 𝒲 e else 0 with hψ
  have hz0 := isKernelElement_zero euclideanMetric (zeroFields (⊤ : Submonoid ℝ)) 𝒲 (-1)
  refine ⟨_, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒲, ψ, fun e => ?_,
    fun _ => Eventually.of_forall fun _ => mem_fieldValues_top _,
    fun e χ a1 a2 a3 => ?_, fun h => ?_⟩
  · simp only [hψ]
    split_ifs
    · exact hk.memLp e
    · exact hz0.memLp e
  · simp only [hψ]
    split_ifs
    · exact hk.integral_eq_zero e χ a1 a2 a3
    · exact hz0.integral_eq_zero e χ a1 a2 a3
  · set c₀ : Fin (n + 2) := 0
    set c₁ : Fin (n + 2) := (0 : Fin (n + 1)).succ
    have hall : ∀ᵐ z ∂volume.restrict (𝒲.region c₀), ∀ μ,
        ambientDeriv (𝒲.chart c₀) z μ 0 = 0 := by
      filter_upwards [h.change_eq c₀ c₁, ae_restrict_mem (𝒲.isOpen_region c₀).measurableSet]
        with z hz hzr μ
      have h' := (hz hzr.1.2 μ).1
      simpa [hψ, dxZero, c₀, c₁, Fin.succ_ne_zero, Atlas.carry_zero] using h'
    have hne : (ae (volume.restrict (𝒲.region c₀))).NeBot := ae_neBot.2 fun h0 =>
      ((𝒲.isOpen_region c₀).measure_ne_zero volume
        ⟨z₀, hbs (subset_tsupport b (by rw [Function.mem_support, hb₀]; exact one_ne_zero))⟩)
          (Measure.restrict_eq_zero.1 h0)
    obtain ⟨z, hz, hzr⟩ := ((hall.and (ae_restrict_mem (𝒲.isOpen_region c₀).measurableSet)).exists
      : ∃ z, _)
    exact det_ambientDeriv_ne_zero (𝒲.isOrientedChart c₀) hzr.1.1
      (Matrix.det_eq_zero_of_column_eq_zero 0 hz)

/-- Some solution in `y⁻¹ L²` is not in `y L²`: the weight is `y^{-λ}`. -/
theorem exists_isKernelElement_weight :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o')
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      IsKernelElement g' F' 𝒲 (-1) ψ ∧
        ¬ ∀ e, MemLp (fun z => z 3 ^ (-1 : ℝ) • ψ e z) 2 (volume.restrict (𝒲.region e)) := by
  obtain ⟨𝒲⟩ := nonempty_atlas_ball (G := (⊤ : Submonoid ℝ))
  refine ⟨_, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒲, dxZero 𝒲,
    (isKernelElement_dxZero_iff (-1) 𝒲).2 (by norm_num), fun h => ?_⟩
  have h' : (1 : ℝ) < 1 / 2 := (memLp_dxZero_iff 1 𝒲).1 h
  norm_num at h'

/-- In `y L²` the pair `(dx⁰, 0)` has every property of a solution but the weight. -/
theorem exists_not_isKernelElement_weight :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o')
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      (∀ e, ∀ᵐ z ∂volume.restrict (𝒲.region e), ψ e z ∈ fieldValues ⊤) ∧
      (∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
        (ψ e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).1 ν) ∧
        (ψ e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).2 ν)) ∧
      (∀ e η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ 𝒲.region e →
        ∫ z in 𝒲.region e,
          transposedLinearization g' F' (𝒲.chart e) (𝒲.triv e) η z (ψ e z) = 0) ∧
      ¬ IsKernelElement g' F' 𝒲 1 ψ := by
  obtain ⟨𝒲⟩ := nonempty_atlas_ball (G := (⊤ : Submonoid ℝ))
  have hk := (isKernelElement_dxZero_iff (-1) 𝒲).2 (by norm_num)
  refine ⟨_, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒲, dxZero 𝒲,
    hk.mem_fieldValues, hk.change_eq, hk.integral_eq_zero, fun h => ?_⟩
  have h' : (1 : ℝ) < 1 / 2 := (isKernelElement_dxZero_iff 1 𝒲).1 h
  norm_num at h'

/-- For the trivial group `(dx⁰, 0)` has every property of a solution but the values. -/
theorem exists_not_isKernelElement_values :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊥ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o')
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      (∀ e, MemLp (fun z => z 3 ^ (-(0 : ℝ)) • ψ e z) 2 (volume.restrict (𝒲.region e))) ∧
      (∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
        (ψ e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).1 ν) ∧
        (ψ e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).2 ν)) ∧
      (∀ e η, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ 𝒲.region e →
        ∫ z in 𝒲.region e,
          transposedLinearization g' F' (𝒲.chart e) (𝒲.triv e) η z (ψ e z) = 0) ∧
      ¬ IsKernelElement g' F' 𝒲 0 ψ := by
  obtain ⟨𝒲⟩ := nonempty_atlas_ball (G := (⊥ : Submonoid ℝ))
  refine ⟨_, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊥, 𝒲, dxZero 𝒲,
    (memLp_dxZero_iff 0 𝒲).2 (by norm_num), fun e d => ?_, fun e χ h1 h2 h3 => ?_, fun h => ?_⟩
  · filter_upwards [ae_restrict_mem (𝒲.isOpen_region e).measurableSet] with z hz hd μ
    exact dxZero_change 𝒲 e d hz hd μ
  · refine (integral_transposedLinearization euclideanMetric (zeroFields ⊥) 𝒲 e
      (contDiffOn_dxZero 𝒲 e) h1 h2 h3).trans (setIntegral_eq_zero_of_forall_eq_zero
        fun z hz => ?_)
    rw [linearization_dxZero 𝒲 hz, map_zero]
  · obtain ⟨e, he⟩ := 𝒲.exists_mem_core (Manifold.ClosedBall.mk 0 (by simp))
    have hz : coords (𝒲.chart e) (Manifold.ClosedBall.mk 0 (by simp)) ∈ 𝒲.region e := by
      refine (coords_mem_region_iff 𝒲 e he).2 ?_
      change _ ∈ (𝓡∂ 4).interior Ball
      rw [Manifold.ClosedBall.interior_eq]
      simp [Manifold.ClosedBall.val_mk]
    have hne : (ae (volume.restrict (𝒲.region e))).NeBot := ae_neBot.2 fun h0 =>
      ((𝒲.isOpen_region e).measure_ne_zero volume ⟨_, hz⟩) (Measure.restrict_eq_zero.1 h0)
    obtain ⟨z, hz0, hzr⟩ :=
      ((ae_eq_zero_of_bot euclideanMetric 0 h e).and
        (ae_restrict_mem (𝒲.isOpen_region e).measurableSet)).exists
    exact det_ambientDeriv_ne_zero (𝒲.isOrientedChart e) hzr.1.1
      (Matrix.det_eq_zero_of_column_eq_zero 0 fun μ => congrFun (congrArg Prod.fst hz0) μ)

/-- On some manifold, at fields that vanish, the transpose of `χ` times the covector that reads the
component on `dy ∧ dx⁰` is `-∂_y χ` at `(dx⁰, 0)`, and not zero. -/
theorem exists_transposedLinearization_curl :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o') (e : Fin 𝒲.size)
      (χ : Coord → ℝ) (z : Coord),
      (∀ v, F'.connectionIn (𝒲.chart e) (𝒲.triv e) v = 0 ∧
        F'.higgsIn (𝒲.chart e) (𝒲.triv e) v = 0) ∧
      ContDiff ℝ ∞ χ ∧ z ∈ 𝒲.region e ∧ fderiv ℝ χ z (Pi.single 3 1) ≠ 0 ∧
      transposedLinearization g' F' (𝒲.chart e) (𝒲.triv e)
        (fun v => χ v • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → Fin 4 → ℝ) (ℝ × ℝ)))) z (Pi.single 0 1, 0) =
        -fderiv ℝ χ z (Pi.single 3 1) := by
  obtain ⟨𝒲, b, ψ, e, -, -, hbs, ⟨z, hz⟩, -, -, -, -⟩ := exists_bump 0
  have hz' : z ∈ 𝒲.region e := hbs (subset_tsupport b hz)
  have hχ : ContDiff ℝ ∞ fun v : Coord => v 3 := contDiff_apply ℝ ℝ (3 : Fin 4)
  refine ⟨_, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒲, e, fun v => v 3, z,
    fun v => connectionIn_higgsIn_zeroFields _ _ v, hχ, hz', ?_,
    transposedLinearization_curl 𝒲 euclideanMetric e hχ hz'⟩
  rw [show (fun v : Coord => v 3) = (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ) from rfl,
    ContinuousLinearMap.fderiv]
  simp

/-- The gauge fixing equation is part of the condition: on some manifold a pair satisfies the
linearised equations weakly, has the other properties of a solution, and is none. -/
theorem exists_not_isKernelElement_gauge :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o')
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      (∀ e, MemLp (fun z => z 3 ^ (-(0 : ℝ)) • ψ e z) 2 (volume.restrict (𝒲.region e))) ∧
      (∀ e, ∀ᵐ z ∂volume.restrict (𝒲.region e), ψ e z ∈ fieldValues ⊤) ∧
      (∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
        (ψ e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).1 ν) ∧
        (ψ e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν • 𝒲.carry e d z ((ψ d (𝒲.change e d z)).2 ν)) ∧
      (∀ e (η : Coord → Target ℝ →L[ℝ] ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ 𝒲.region e → (∀ v w, η v (0, 0, w) = 0) →
          ∫ z in 𝒲.region e,
            transposedLinearization g' F' (𝒲.chart e) (𝒲.triv e) η z (ψ e z) = 0) ∧
      ¬ IsKernelElement g' F' 𝒲 0 ψ := by
  obtain ⟨𝒲⟩ := nonempty_atlas_ball (G := (⊤ : Submonoid ℝ))
  have hM := memLp_halfSquarePair 𝒲
  have hC := contDiffOn_halfSquarePair 𝒲
  have hch : ∀ e d, ∀ᵐ z ∂volume.restrict (𝒲.region e), param (𝒲.chart e) z ∈ 𝒲.core d → ∀ μ,
      (halfSquarePair 𝒲 e z).1 μ = ∑ ν, 𝒲.jacobian e d z μ ν •
          𝒲.carry e d z ((halfSquarePair 𝒲 d (𝒲.change e d z)).1 ν) ∧
      (halfSquarePair 𝒲 e z).2 μ = ∑ ν, 𝒲.jacobian e d z μ ν •
          𝒲.carry e d z ((halfSquarePair 𝒲 d (𝒲.change e d z)).2 ν) := fun e d => by
    filter_upwards [ae_restrict_mem (𝒲.isOpen_region e).measurableSet] with z hz hd μ
    exact halfSquarePair_change 𝒲 e d hz hd μ
  refine ⟨_, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒲, halfSquarePair 𝒲, hM,
    fun _ => Eventually.of_forall fun _ => mem_fieldValues_top _, hch, fun e η h1 h2 h3 h4 => ?_,
    fun h => ?_⟩
  · refine (integral_transposedLinearization euclideanMetric (zeroFields ⊤) 𝒲 e (hC e) h1 h2 h3
      ).trans (setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_)
    rw [linearization_halfSquarePair 𝒲 hz]
    exact h4 z (-1)
  · obtain ⟨e, he⟩ := 𝒲.exists_mem_core (Manifold.ClosedBall.mk 0 (by simp))
    have hz : coords (𝒲.chart e) (Manifold.ClosedBall.mk 0 (by simp)) ∈ 𝒲.region e := by
      refine (coords_mem_region_iff 𝒲 e he).2 ?_
      change _ ∈ (𝓡∂ 4).interior Ball
      rw [Manifold.ClosedBall.interior_eq]
      simp [Manifold.ClosedBall.val_mk]
    have hL := (isKernelElement_iff_linearization_eq_zero euclideanMetric (zeroFields ⊤) 𝒲 0 hM
      (fun _ => Eventually.of_forall fun _ => mem_fieldValues_top _) hch hC).1 h e _ hz
    rw [linearization_halfSquarePair 𝒲 hz] at hL
    simp at hL

end Ball

section Pole

open HalfSpace

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] {H : Submonoid 𝔹}

/-- The values of the fields enter: at the pole of the half space the transpose of `χ` times a
covector `ℓ` on the gauge component takes the value `-y⁻¹ χ ℓ [t₀, X]` at `(0, X dx⁰)`. -/
theorem transposedLinearization_pole {t : Fin 3 → 𝔹}
    (ht : ∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra H)) (X : 𝔹) (ℓ : 𝔹 →L[ℝ] ℝ)
    {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ) {z : Coord} (hz : 0 < z 3) :
    transposedLinearization HalfSpace.metric (poleFields t ht) HalfSpace.chart PUnit.unit
        (fun v => χ v • (ℓ.comp (ContinuousLinearMap.snd ℝ 𝔹 𝔹)).comp
          (ContinuousLinearMap.snd ℝ (Fin 4 → Fin 4 → 𝔹) (𝔹 × 𝔹))) z
        (0, Pi.single 0 X) = -(χ z * (z 3)⁻¹ * ℓ (t 0 * X - X * t 0)) := by
  have hc : ∀ v, (poleFields t ht).connectionIn HalfSpace.chart PUnit.unit v = 0 := fun v =>
    congrFun (connectionIn_poleFields HalfSpace.chart PUnit.unit) v
  have hh : (poleFields t ht).higgsIn HalfSpace.chart PUnit.unit z 0 = (z 3)⁻¹ • t 0 :=
    higgsIn_poleFields hz PUnit.unit 0
  set K : Fin 4 → Target 𝔹 := fun μ => jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0
    ((0, Pi.single μ 0), (0, Pi.single μ (Pi.single 0 X)))
  have hev : ∀ μ : Fin 4, (fun v => χ v * ℓ (linearization HalfSpace.metric (poleFields t ht)
      HalfSpace.chart PUnit.unit v ((0, Pi.single μ 0), (0, Pi.single μ (Pi.single 0 X)))).2.2) =ᶠ[𝓝 z]
      fun v => χ v * ℓ (K μ).2.2 := fun μ => by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz] with v (hv : 0 < v 3)
    simp [K, linearization, jetLinearization, hc, gram_chart hv.le,
      divCoeff_chart hv.le]
  simp only [transposedLinearization, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', smul_eq_mul, (hev _).fderiv_eq,
    fderiv_mul_const (hχ.differentiable (by simp) z)]
  simp [K, linearization, jetLinearization, hc, hh,
    gram_chart hz.le, divCoeff_chart hz.le, divergence, Matrix.one_apply, Fin.sum_univ_four,
    smul_sub, mul_assoc, mul_sub]

end Pole

end KapustinWitten.KernelElementSanity

end
