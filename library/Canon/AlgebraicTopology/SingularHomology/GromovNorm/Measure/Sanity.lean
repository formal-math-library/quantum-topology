import Canon.AlgebraicTopology.SingularHomology.GromovNorm.Measure

noncomputable section

open CategoryTheory Simplicial Opposite MeasureTheory
open scoped ContDiff ENNReal

namespace TopCat

/-- The Dirac signed measure pushed forward along a measurable map is the Dirac signed measure at
the image point. -/
theorem map_dirac_toSignedMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (x : α) :
    (Measure.dirac x).toSignedMeasure.map f = (Measure.dirac (f x)).toSignedMeasure := by
  ext s hs
  rw [VectorMeasure.map_apply _ hf hs, Measure.toSignedMeasure_apply_measurable (hf hs),
    Measure.toSignedMeasure_apply_measurable hs]
  simp only [Measure.real, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hf hs)]
  rfl

/-- A Dirac signed measure has total mass `1`. -/
theorem dirac_toSignedMeasure_univ {α : Type*} [MeasurableSpace α] (x : α) :
    (Measure.dirac x).toSignedMeasure Set.univ = 1 := by
  simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, Measure.real]

/-- A Dirac signed measure vanishes on measurable sets missing its point. -/
theorem dirac_toSignedMeasure_apply_of_notMem {α : Type*} [MeasurableSpace α] {x : α}
    {s : Set α} (hs : MeasurableSet s) (hx : x ∉ s) :
    (Measure.dirac x).toSignedMeasure s = 0 := by
  simp [Measure.toSignedMeasure_apply_measurable hs, Measure.real, Measure.dirac_apply' _ hs, hx]

/-- The total mass of a finite measure, read through its signed measure. -/
theorem toSignedMeasure_univ_of_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {c : ℝ≥0∞} (h : μ Set.univ = c) :
    μ.toSignedMeasure Set.univ = c.toReal := by
  rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, Measure.real, h]

/-- The total variation of a Dirac mass is that Dirac mass. -/
theorem totalVariation_dirac {α : Type*} [MeasurableSpace α] (x : α) :
    (Measure.dirac x).toSignedMeasure.totalVariation = Measure.dirac x := by
  have h : (Measure.dirac x).toSignedMeasure.toJordanDecomposition =
      ⟨Measure.dirac x, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.totalVariation, h]

/-- `|μ(C(Δᵏ, X))| ≤ ‖μ‖`. -/
theorem abs_apply_univ_le {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α) :
    |μ Set.univ| ≤ (μ.totalVariation Set.univ).toReal := by
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
  simp only [JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable MeasurableSet.univ, SignedMeasure.totalVariation,
    Measure.add_apply, Measure.real]
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), abs_le]
  have h1 := (μ.toJordanDecomposition.posPart Set.univ).toReal_nonneg
  have h2 := (μ.toJordanDecomposition.negPart Set.univ).toReal_nonneg
  constructor <;> linarith

/-- The sum of the coefficients of a real singular chain. -/
def coeffSum (X : TopCat.{0}) (k : ℕ) : X.RealSingularChain k →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun _ => 1

/-- The total mass of the Dirac chain of `c` is the sum of the coefficients of `c`. -/
theorem diracChain_apply_univ (X : TopCat.{0}) (k : ℕ) (c : X.RealSingularChain k) :
    X.diracChain k c Set.univ = coeffSum X k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_apply, ha, hb]
  | single σ a =>
    rw [diracChain, coeffSum, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      smul_apply]
    exact congrArg (a • ·) (dirac_toSignedMeasure_univ _)

/-- A singular boundary in degree `0` has coefficient sum `0`. -/
theorem coeffSum_realSingularBoundary (X : TopCat.{0}) (b : X.RealSingularChain 1) :
    coeffSum X 0 (X.realSingularBoundary 0 b) = 0 := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single σ a => simp [coeffSum, realSingularBoundary, Fin.sum_univ_two]

/-- A measure boundary in degree `0` has total mass `0`. -/
theorem measureBoundary_apply_univ (X : TopCat.{0}) (ν : SignedMeasure (X.SimplexSpace 1)) :
    X.measureBoundary 0 ν Set.univ = 0 := by
  simp [measureBoundary, Fin.sum_univ_two,
    VectorMeasure.map_apply _ (simplexFace (X := X) (0 : Fin 2)).continuous.measurable
      MeasurableSet.univ,
    VectorMeasure.map_apply _ (simplexFace (X := X) (1 : Fin 2)).continuous.measurable
      MeasurableSet.univ]

/-- Every real chain of degree `0` is a cycle. -/
theorem mem_realSingularCycles_zero (X : TopCat.{0}) (c : X.RealSingularChain 0) :
    c ∈ X.realSingularCycles 0 :=
  Submodule.mem_top

/-- The class `[c σ₀] ∈ H₀(X; ℝ)` of a multiple of a point. -/
def pointClass (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌) (c : ℝ) :
    X.RealSingularHomology 0 :=
  RealSingularHomology.mk ⟨_, mem_realSingularCycles_zero X (Finsupp.single σ₀ c)⟩

/-- The Dirac chain of `c σ₀` is a measure `0`-cycle (it is supported on one simplex). -/
theorem diracChain_single_mem (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌) (c : ℝ) :
    X.diracChain 0 (Finsupp.single σ₀ c) ∈ X.measureCycles 0 := by
  show _ ∈ X.measureChains 0
  rw [diracChain, Finsupp.linearCombination_single]
  refine Submodule.smul_mem _ c (show ∃ K, IsCompact K ∧
      ∀ s, MeasurableSet s → Disjoint s K → _
    from ⟨({X.toSSetObjEquiv _ σ₀} : Set (X.SimplexSpace 0)), isCompact_singleton,
      fun s hs hd => ?_⟩)
  exact dirac_toSignedMeasure_apply_of_notMem hs (Set.disjoint_singleton_right.1 hd)

/-- The Dirac chain of `c σ₀` represents `[c σ₀]`. -/
theorem represents_pointClass (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌) (c : ℝ) :
    IsMeasureRepresentative (X.diracChain 0 (Finsupp.single σ₀ c)) (pointClass X σ₀ c) :=
  ⟨diracChain_single_mem X σ₀ c,
    ⟨_, mem_realSingularCycles_zero X (Finsupp.single σ₀ c)⟩, rfl,
    by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- Every measure chain representing `[c σ₀]` has norm at least `|c|` (it has total mass `c`). -/
theorem abs_le_measureChainNorm (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌) (c : ℝ)
    (μ : SignedMeasure (X.SimplexSpace 0))
    (h : IsMeasureRepresentative μ (pointClass X σ₀ c)) :
    |c| ≤ measureChainNorm μ := by
  obtain ⟨-, z, hz, hμ⟩ := h
  obtain ⟨ν, -, hν⟩ := Submodule.mem_map.1 hμ
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk (Finsupp.single σ₀ c) at hz
  obtain ⟨b, hb⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.eq _).1 hz)
  have h2 := congrArg (coeffSum X 0) hb
  rw [coeffSum_realSingularBoundary, map_sub] at h2
  have h3 : coeffSum X 0 (Finsupp.single σ₀ c) = c := by simp [coeffSum]
  have hmass : μ Set.univ = c := by
    rw [← sub_add_cancel μ (X.diracChain 0 z), ← hν, add_apply, measureBoundary_apply_univ,
      diracChain_apply_univ]
    linarith
  rw [← hmass]
  exact abs_apply_univ_le μ

/-- The measure norm of `[c σ₀]` is `1` when the Dirac chain `c δ_{σ₀}` has norm `1`. -/
theorem measureGromovNorm_pointClass_eq_one (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌)
    (c : ℝ)
    (hc : |c| = 1) (hn : measureChainNorm (X.diracChain 0 (Finsupp.single σ₀ c)) = 1) :
    measureGromovNorm (pointClass X σ₀ c) = 1 := by
  have hbdd : BddBelow (Set.range
      fun μ : {μ // IsMeasureRepresentative μ (pointClass X σ₀ c)} =>
        measureChainNorm μ.1) := ⟨0, by rintro _ ⟨μ, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have : Nonempty {μ // IsMeasureRepresentative μ (pointClass X σ₀ c)} :=
    ⟨⟨_, represents_pointClass X σ₀ c⟩⟩
  rw [measureGromovNorm]
  refine le_antisymm ((ciInf_le hbdd ⟨_, represents_pointClass X σ₀ c⟩).trans_eq hn) ?_
  exact le_ciInf fun μ => hc ▸ abs_le_measureChainNorm X σ₀ c μ.1 μ.2

/-- The measure boundary of a Dirac chain is the Dirac chain of the singular boundary: `∂` on
measure chains extends `∂` on singular chains (faces and signs agree). -/
theorem measureBoundary_diracChain (X : TopCat.{0}) (k : ℕ) (c : X.RealSingularChain (k + 1)) :
    X.measureBoundary k (X.diracChain (k + 1) c) = X.diracChain k (X.realSingularBoundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    simp only [diracChain, realSingularBoundary, Finsupp.linearCombination_single, map_smul,
      map_sum, measureBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      VectorMeasure.mapₗ_apply, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact map_dirac_toSignedMeasure (simplexFace i).continuous.measurable _

/-- The norm of the measure chain `-δ_σ` is `1`: the norm counts the negative part. -/
theorem measureChainNorm_neg_dirac (X : TopCat.{0}) {k : ℕ} (σ : X.SimplexSpace k) :
    measureChainNorm (-(Measure.dirac σ).toSignedMeasure) = 1 := by
  simp [measureChainNorm, SignedMeasure.totalVariation_neg, totalVariation_dirac]

/-- The norm of the measure chain `δ_σ` is `1`. -/
theorem measureChainNorm_dirac (X : TopCat.{0}) {k : ℕ} (σ : X.SimplexSpace k) :
    measureChainNorm (Measure.dirac σ).toSignedMeasure = 1 := by
  simp [measureChainNorm, totalVariation_dirac]

/-- The constant `0`-simplex at `n` of the discrete space `ℕ`. -/
def constSimplexNat (n : ℕ) : (TopCat.of ℕ).SimplexSpace 0 :=
  ContinuousMap.const (stdSimplex ℝ (Fin 1)) n

/-- The measure `Σ 2⁻ⁿ δ_{const n}` on `C(Δ⁰, ℕ)`. -/
def geomDiracNat : Measure ((TopCat.of ℕ).SimplexSpace 0) :=
  Measure.sum fun n => (2⁻¹ : ℝ≥0∞) ^ n • Measure.dirac (constSimplexNat n)

/-- `Σ 2⁻ⁿ δ_{const n}` is finite (of mass `2`). -/
instance : IsFiniteMeasure geomDiracNat := ⟨by
  simp [geomDiracNat, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]⟩

/-- Measure chains exclude a measure without compact support: on the discrete space `ℕ`, the
finite signed measure `Σ 2⁻ⁿ δ_{const n}` charges every `0`-simplex `const n`, while a compact
set of `C(Δ⁰, ℕ)` evaluates at the vertex to a finite set of `ℕ`.
Catalogue: qt-def-measure-chain-gromov-measure-homology-chain. -/
theorem toSignedMeasure_geomDiracNat_notMem_measureChains :
    geomDiracNat.toSignedMeasure ∉ (TopCat.of ℕ).measureChains 0 := by
  rintro ⟨K, hK, hμ⟩
  let ev : C((TopCat.of ℕ).SimplexSpace 0, ℕ) :=
    ⟨fun σ => (show C(stdSimplex ℝ (Fin 1), ℕ) from σ) (stdSimplex.vertex 0),
      continuous_eval_const (F := C(stdSimplex ℝ (Fin 1), ℕ)) _⟩
  obtain ⟨N, hN⟩ := (hK.image ev.continuous).finite_of_discrete.bddAbove
  have hs : MeasurableSet (ev ⁻¹' {N + 1}) :=
    ((isOpen_discrete _).preimage ev.continuous).measurableSet
  have hd : Disjoint (ev ⁻¹' {N + 1}) K := Set.disjoint_left.2 fun σ hσ hσK => by
    have := hN ⟨σ, hσK, rfl⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hσ
    omega
  have hpos : (2⁻¹ : ℝ≥0∞) ^ (N + 1) ≤ geomDiracNat (ev ⁻¹' {N + 1}) := by
    refine le_trans ?_ ((ENNReal.le_tsum (N + 1)).trans (Measure.le_sum_apply _ _))
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (by rfl), smul_eq_mul, mul_one]
  have h0 := hμ _ hs hd
  rw [Measure.toSignedMeasure_apply_measurable hs, Measure.real,
    ENNReal.toReal_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
      (le_zero_iff.1 (h0 ▸ hpos))
  · exact measure_ne_top _ _ h0

/-- `‖[σ₀]‖ = 1` in `H₀(X; ℝ)` for the measure-chain norm. -/
theorem measureGromovNorm_pointClass_one (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌) :
    measureGromovNorm (pointClass X σ₀ 1) = 1 :=
  measureGromovNorm_pointClass_eq_one X σ₀ 1 (by simp) (by
    rw [diracChain, Finsupp.linearCombination_single, one_smul]
    exact measureChainNorm_dirac X _)

/-- `‖-[σ₀]‖ = 1` in `H₀(X; ℝ)` for the measure-chain norm. -/
theorem measureGromovNorm_pointClass_neg_one (X : TopCat.{0}) (σ₀ : (toSSet.obj X) _⦋0⦌) :
    measureGromovNorm (pointClass X σ₀ (-1)) = 1 :=
  measureGromovNorm_pointClass_eq_one X σ₀ (-1) (by simp) (by
    rw [diracChain, Finsupp.linearCombination_single, neg_one_smul]
    exact measureChainNorm_neg_dirac X _)

/-- `ℤ/2`, written multiplicatively, discrete, every set measurable. -/
def C2 : Type := Multiplicative (ZMod 2)

/-- The group structure of `C2`. -/
instance : Group C2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

/-- Every set of `C2` is measurable. -/
instance : MeasurableSpace C2 := ⊤

/-- Singletons of `C2` are measurable. -/
instance : MeasurableSingletonClass C2 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `C2` as a discrete space. -/
instance : TopologicalSpace C2 := ⊥

/-- `C2` is discrete. -/
instance : DiscreteTopology C2 := ⟨rfl⟩

/-- The space `C2`. -/
abbrev spaceC2 : TopCat.{0} := TopCat.of C2

/-- `C2` acts on itself by left multiplication. -/
instance : MulAction C2 spaceC2 := inferInstanceAs (MulAction C2 C2)

/-- The action is by continuous maps. -/
instance : ContinuousConstSMul C2 spaceC2 := ⟨fun _ => continuous_of_discreteTopology⟩

/-- Twice the counting measure on `C2`. -/
def μ2 : Measure C2 := (2 : ℝ≥0∞) • Measure.count

/-- `{1}` is a fundamental domain for `C2` acting on itself. -/
theorem isFundamentalDomain_one : IsFundamentalDomain (⊤ : Subgroup C2) ({1} : Set C2) μ2 :=
  IsFundamentalDomain.mk' MeasurableSpace.measurableSet_top.nullMeasurableSet fun x =>
    ⟨⟨x⁻¹, Subgroup.mem_top _⟩, by simp [Subgroup.smul_def], fun g hg => Subtype.ext <|
      eq_inv_of_mul_eq_one_left (by simpa [Subgroup.smul_def] using hg)⟩

/-- `μ2` restricted to `{1}` is finite. -/
instance : IsFiniteMeasure (μ2.restrict ({1} : Set C2)) := ⟨by simp [μ2]⟩

/-- Smearing a simplex over `Γ \ G` with `Γ = G = ℤ/2` and `μ = 2 · count` gives total mass
`μ(F) = 2`, not `μ(G) = 4`: only one representative per coset is used. -/
theorem smear_apply_univ (σ : spaceC2.SimplexSpace 0) :
    smear μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) σ Set.univ = 2 := by
  rw [smear, Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ]
  simp [μ2]

/-- Over `Γ = G = ℤ/2` with `F = {1}`, `μ = 2 · count` and `p = id`, `smear(σ)` is `2 δ_σ`:
only `g = 1` is used, it moves `σ` to `1 • σ = σ`, and the Dirac mass carries the weight
`μ(F) = 2`. -/
theorem smear_eq_two_smul_dirac {k : ℕ} (σ : spaceC2.SimplexSpace k) :
    smear μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) σ =
      (2 : ℝ≥0∞) • Measure.dirac σ := by
  have h1 : (show spaceC2.SimplexSpace k from (ContinuousMap.id spaceC2).comp
      ((⟨((1 : C2) • ·), continuous_const_smul (1 : C2)⟩ : C(spaceC2, spaceC2)).comp σ)) =
        σ :=
    ContinuousMap.ext fun t =>
      one_smul C2 ((show C(stdSimplex ℝ (Fin (k + 1)), spaceC2) from σ) t)
  ext s hs
  rw [smear, Measure.map_apply measurable_from_top hs, μ2, Measure.restrict_smul,
    Measure.restrict_singleton, Measure.count_singleton, one_smul, Measure.smul_apply,
    Measure.smul_apply, Measure.dirac_apply' _ MeasurableSpace.measurableSet_top,
    Measure.dirac_apply' _ hs]
  congr 1
  exact congrArg (s.indicator 1) h1

/-- Smearing over `C2` gives a finite measure. -/
instance isFiniteMeasure_smear {k : ℕ} (σ : spaceC2.SimplexSpace k) :
    IsFiniteMeasure (smear μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) σ) :=
  Measure.isFiniteMeasure_map _ _

/-- The signed measure of `smear(σ)` over `C2` is `2 δ_σ`. -/
theorem toSignedMeasure_smear {k : ℕ} (σ : spaceC2.SimplexSpace k) :
    (smear μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) σ).toSignedMeasure =
      (2 : ℝ) • (Measure.dirac σ).toSignedMeasure := by
  ext s hs
  rw [smul_apply, Measure.toSignedMeasure_apply_measurable hs,
    Measure.toSignedMeasure_apply_measurable hs, Measure.real, Measure.real,
    smear_eq_two_smul_dirac, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, smul_eq_mul]
  norm_num

/-- Over `C2`, `smearChain = 2 · diracChain` on real singular chains of `C2`. -/
theorem smearChain_eq_two_smul_diracChain (k : ℕ) :
    smearChain μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) k =
      (2 : ℝ) • spaceC2.diracChain k := by
  refine Finsupp.lhom_ext fun σ a => ?_
  rw [smearChain, Finsupp.linearCombination_single, LinearMap.smul_apply, diracChain,
    Finsupp.linearCombination_single, smul_comm]
  exact congrArg (a • ·) (toSignedMeasure_smear _)

/-- Smearing commutes with the boundary over `C2`:
`∂ (smearChain c) = smearChain (∂ c)` for every real singular `(k+1)`-chain `c` of `C2`. -/
theorem measureBoundary_smearChain (k : ℕ) (c : spaceC2.RealSingularChain (k + 1)) :
    spaceC2.measureBoundary k
        (smearChain μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) (k + 1) c) =
      smearChain μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2) k
        (spaceC2.realSingularBoundary k c) := by
  rw [smearChain_eq_two_smul_diracChain, smearChain_eq_two_smul_diracChain,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, measureBoundary_diracChain]

/-- The non-identity element of `C2`. -/
def genC2 : C2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- `C2` is finite. -/
instance : Fintype C2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

/-- `C2` has decidable equality. -/
instance : DecidableEq C2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

/-- The generator of `C2` is not the identity. -/
theorem genC2_ne_one : genC2 ≠ 1 := by decide

/-- The counting measure on `C2` is `δ_1 + δ_g`. -/
theorem count_C2 : (Measure.count : Measure C2) = Measure.dirac 1 + Measure.dirac genC2 := by
  rw [Measure.count, Measure.sum_fintype,
    show (Finset.univ : Finset C2) = {1, genC2} by decide, Finset.sum_pair (by decide)]

/-- `Set.univ` is a fundamental domain for the trivial subgroup of `C2`. -/
theorem isFundamentalDomain_univ :
    IsFundamentalDomain (⊥ : Subgroup C2) (Set.univ : Set C2) μ2 :=
  IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun _ =>
    ⟨1, Set.mem_univ _, fun g _ => Subtype.ext (Subgroup.mem_bot.1 g.2)⟩

/-- `μ2` is finite. -/
instance : IsFiniteMeasure (μ2.restrict (Set.univ : Set C2)) := ⟨by simp [μ2, count_C2]⟩

/-- Translating a simplex of `C2` by the generator `g` moves it: `g • σ ≠ σ`. -/
theorem genC2_smul_simplex_ne {k : ℕ} (σ : spaceC2.SimplexSpace k) :
    (show spaceC2.SimplexSpace k from
      (⟨(genC2 • ·), continuous_const_smul genC2⟩ : C(spaceC2, spaceC2)).comp σ) ≠ σ := by
  intro h
  have := congrArg (fun τ : C(stdSimplex ℝ (Fin (k + 1)), spaceC2) =>
    τ ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩) h
  exact genC2_ne_one (mul_eq_right.1 this)

/-- Over `G = ℤ/2` with `Γ = ⊥`, `F = G`, `μ = 2 · count` and `p = id`, both group elements
contribute: `smear(σ) = 2 (δ_σ + δ_{g • σ})`, and `g • σ ≠ σ` (`genC2_smul_simplex_ne`), so the
action `g • ·` is exercised.
Catalogue: qt-con-smearing-construction. -/
theorem smear_bot_univ {k : ℕ} (σ : spaceC2.SimplexSpace k) :
    smear μ2 ⊥ Set.univ isFundamentalDomain_univ (ContinuousMap.id spaceC2) σ =
      (2 : ℝ≥0∞) • (Measure.dirac σ + Measure.dirac (show spaceC2.SimplexSpace k from
        (⟨(genC2 • ·), continuous_const_smul genC2⟩ : C(spaceC2, spaceC2)).comp σ)) := by
  rw [smear, Measure.restrict_univ, μ2, count_C2, Measure.map_smul,
    Measure.map_add _ _ measurable_from_top, Measure.map_dirac' measurable_from_top,
    Measure.map_dirac' measurable_from_top]
  congr 3
  exact ContinuousMap.ext fun t =>
    one_smul C2 ((show C(stdSimplex ℝ (Fin (k + 1)), spaceC2) from σ) t)

/-- Lifting through a trivial covering `id : X → X` returns the simplex itself. -/
theorem liftSimplex_id {X : TopCat.{0}} (hq : IsCoveringMap (ContinuousMap.id X))
    (hs : Function.Surjective (ContinuousMap.id X)) {k : ℕ} (τ : (toSSet.obj X) _⦋k⦌) :
    liftSimplex (ContinuousMap.id X) hq hs τ = τ := by
  have := (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  have := (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  rw [liftSimplex, Equiv.symm_apply_eq]
  exact ContinuousMap.ext fun t => congrFun (Exists.choose_spec (ExistsUnique.exists
    (hq.existsUnique_continuousMap_lifts (X.toSSetObjEquiv _ τ) (stdSimplex.vertex 0) _
      (hs _).choose_spec))).2 t

/-- `smear_{X,M}` with `N = X` (no lift needed) is the smearing `C_k(X; ℝ) → C_k(M)`. -/
theorem smearBetween_id {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G)
    (Γ : Subgroup G) (F : Set G) (hF : IsFundamentalDomain Γ F μ)
    [IsFiniteMeasure (μ.restrict F)]
    {X M : TopCat.{0}} [MulAction G X] [ContinuousConstSMul G X]
    (hq : IsCoveringMap (ContinuousMap.id X)) (hs : Function.Surjective (ContinuousMap.id X))
    (p : C(X, M)) (k : ℕ) :
    smearBetween μ Γ F hF (ContinuousMap.id X) hq hs p k = smearChain μ Γ F hF p k := by
  have h : (liftSimplex (ContinuousMap.id X) hq hs (k := k)) = id := funext (liftSimplex_id hq hs)
  rw [smearBetween, h, Finsupp.lmapDomain_id, LinearMap.comp_id]

/-- `smear_{N,M}` of a simplex has mass `μ(F) = 2` in the `ℤ/2` example (Haar measure as given,
not renormalised to a probability measure). -/
theorem smearBetween_apply_univ (τ : (toSSet.obj spaceC2) _⦋0⦌) :
    smearBetween μ2 ⊤ {1} isFundamentalDomain_one (ContinuousMap.id spaceC2)
      (IsCoveringMap.of_discreteTopology _)
      (show Function.Surjective (ContinuousMap.id spaceC2) from Function.surjective_id)
      (ContinuousMap.id spaceC2) 0
      (Finsupp.single τ 1) Set.univ = 2 := by
  rw [smearBetween, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    smearChain, Finsupp.linearCombination_single, one_smul]
  exact (@toSignedMeasure_univ_of_eq _ _ _ (Measure.isFiniteMeasure_map _ _) _
    (smear_apply_univ _)).trans (by norm_num)

/-- Pulling back a `0`-form along any linear map does nothing. -/
theorem compContinuousLinearMapₗ_fin0 (L : ℝ →L[ℝ] ℝ) (a : ℝ [⋀^Fin 0]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.compContinuousLinearMapₗ L a = a := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMapₗ_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  exact i.elim0

/-- Translations have derivative the identity. -/
theorem fderiv_translation (g : Multiplicative ℝ) (x : ℝ) :
    fderiv ℝ (fun y : ℝ => g • y) x = ContinuousLinearMap.id ℝ ℝ :=
  ((hasFDerivAt_id x).const_add (Multiplicative.toAdd g)).fderiv

/-- The exterior derivative of a constant form is `0`. -/
theorem extDeriv_const {n : ℕ} (c : ℝ [⋀^Fin n]→L[ℝ] ℝ) :
    extDeriv (fun _ : ℝ => c) = 0 := by
  funext x
  rw [extDeriv, fderiv_const_apply, ContinuousAlternatingMap.alternatizeUncurryFin, map_zero,
    Pi.zero_apply]

/-- A translation-invariant `0`-form on `ℝ` is constant. -/
theorem eq_const_of_mem_invariantForms (f : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ)
    (hf : f ∈ MulAction.invariantForms (Multiplicative ℝ) ℝ 0) : f = fun _ => f 0 := by
  funext x
  have h := hf.2 (Multiplicative.ofAdd x) 0
  rw [compContinuousLinearMapₗ_fin0] at h
  simpa using h

/-- The constant `0`-form `1`. -/
def one0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) 1

/-- The invariant `1`-form `dx` on `ℝ`. -/
def dx : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
    (ContinuousLinearMap.id ℝ ℝ)

/-- For `ℝ` acting on itself by translation, `H⁰_G(ℝ)` is the constants: every closed
invariant `0`-form is constant, and the constant `1` is a nonzero class. -/
theorem invariantCohomology_zero_translation :
    (∀ w ∈ MulAction.invariantClosedForms (Multiplicative ℝ) ℝ 0, ∃ c, ∀ x, w x = c) ∧
      one0 ∈ MulAction.invariantClosedForms (Multiplicative ℝ) ℝ 0 ∧
      one0 ∉ MulAction.invariantExactForms (Multiplicative ℝ) ℝ 0 := by
  refine ⟨?_, Submodule.mem_map.2 ⟨⟨one0, And.intro contDiff_const fun g x =>
    compContinuousLinearMapₗ_fin0 _ _⟩, LinearMap.mem_ker.2 (extDeriv_const _), rfl⟩,
    fun h => ?_⟩
  · rintro w ⟨⟨w, hw⟩, -, rfl⟩
    exact ⟨w 0, fun x => congrFun (eq_const_of_mem_invariantForms w hw) x⟩
  · have h0 : one0 = 0 := (Submodule.mem_bot ℝ).1 h
    have := congrArg (fun w => w 0 (Fin.elim0 : Fin 0 → ℝ)) h0
    simp [one0] at this

/-- `dx` is a closed invariant `1`-form that is not `d` of an invariant `0`-form, so
`H¹_G(ℝ) ≠ 0` for translations (although `dx = d(x)` in de Rham cohomology). -/
theorem dx_closed_not_invariantExact :
    dx ∈ MulAction.invariantClosedForms (Multiplicative ℝ) ℝ 1 ∧
      dx ∉ MulAction.invariantExactForms (Multiplicative ℝ) ℝ 1 := by
  refine ⟨Submodule.mem_map.2 ⟨⟨dx, And.intro contDiff_const fun g x => ?_⟩,
    LinearMap.mem_ker.2 (extDeriv_const _), rfl⟩, fun h => ?_⟩
  · rw [fderiv_translation]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [dx]
  · obtain ⟨⟨f, hf⟩, hfd⟩ := LinearMap.mem_range.1 h
    change extDeriv f = dx at hfd
    rw [eq_const_of_mem_invariantForms f hf, extDeriv_const] at hfd
    have := congrArg (fun w => w 0 ![1]) hfd
    simp [dx] at this

/-- The transfer of the identity map is the identity (each simplex is its only lift). -/
theorem averagingTransfer_id (X : TopCat.{0}) (k : ℕ) :
    averagingTransfer (𝟙 X) k = LinearMap.id := by
  refine Finsupp.lhom_ext fun σ a => ?_
  have hL (τ : (toSSet.obj X) _⦋k⦌) : (toSSet.map (𝟙 X)).app (op ⦋k⦌) τ = τ := by
    rw [CategoryTheory.Functor.map_id]; rfl
  let _ : Unique {τ : (toSSet.obj X) _⦋k⦌ // (toSSet.map (𝟙 X)).app (op ⦋k⦌) τ = σ} :=
    { default := ⟨σ, hL σ⟩, uniq := fun τ => Subtype.ext ((hL τ.1).symm.trans τ.2) }
  rw [averagingTransfer, Finsupp.linearCombination_single, Nat.card_unique,
    finsum_eq_sum_of_fintype, Fintype.sum_unique]
  simp only [Nat.cast_one, inv_one, one_smul, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rfl

/-- The two-sheeted cover `Fin 2 → pt`. -/
def coverFin2 : TopCat.of (Fin 2) ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- `p ∘ transfer = id` for the two-sheeted cover `Fin 2 → pt`: the two lifts are averaged, not
summed. -/
theorem pushRealChain_averagingTransfer (k : ℕ)
    (σ : (toSSet.obj (TopCat.of PUnit.{1})) _⦋k⦌) :
    pushRealChain coverFin2 k (averagingTransfer coverFin2 k (Finsupp.single σ 1)) =
      Finsupp.single σ 1 := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have : Finite {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ} := by
    refine Finite.of_injective (fun τ => (TopCat.of (Fin 2)).toSSetObjEquiv _ τ.1
      (stdSimplex.vertex 0)) fun τ₁ τ₂ h => Subtype.ext ?_
    apply ((TopCat.of (Fin 2)).toSSetObjEquiv _).injective
    refine ContinuousMap.ext fun t => ?_
    exact (PreconnectedSpace.constant ‹_› (ContinuousMap.continuous _)).trans
      (h.trans (PreconnectedSpace.constant ‹_› (ContinuousMap.continuous _)))
  have : Nonempty {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ} :=
    ⟨⟨((TopCat.of (Fin 2)).toSSetObjEquiv _).symm (ContinuousMap.const _ 0),
      ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective
        (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩⟩
  let _ := Fintype.ofFinite {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ}
  rw [averagingTransfer, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    map_smul, map_sum, Nat.card_eq_fintype_card]
  have hpush (τ : {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ}) :
      pushRealChain coverFin2 k (Finsupp.single τ.1 1) = Finsupp.single σ 1 := by
    rw [pushRealChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, τ.2]
  simp only [hpush, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2
    Fintype.card_ne_zero), one_smul]

/-- The fibre of `coverFin2` over a `k`-simplex of the point has exactly two elements (the two
constant lifts), so the guard `Nat.card {τ // …} ≠ 0` of `averagingTransfer` holds. -/
theorem natCard_fiber_coverFin2 (k : ℕ) (σ : (toSSet.obj (TopCat.of PUnit.{1})) _⦋k⦌) :
    Nat.card {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ} = 2 := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  refine (Nat.card_congr (β := Fin 2)
    { toFun := fun τ => (TopCat.of (Fin 2)).toSSetObjEquiv _ τ.1 (stdSimplex.vertex 0)
      invFun := fun i => ⟨((TopCat.of (Fin 2)).toSSetObjEquiv _).symm (ContinuousMap.const _ i),
        ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective
          (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
      left_inv := fun τ => Subtype.ext ?_
      right_inv := fun i => ?_ }).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin 2))
  · apply ((TopCat.of (Fin 2)).toSSetObjEquiv _).injective
    rw [Equiv.apply_symm_apply]
    exact ContinuousMap.ext fun t => PreconnectedSpace.constant ‹_›
      (ContinuousMap.continuous ((TopCat.of (Fin 2)).toSSetObjEquiv _ τ.1))
  · simp

/-- For the two-sheeted cover `Fin 2 → pt`, the transfer of a simplex `σ` gives each of its two
lifts the coefficient `1/2` — not the out-of-guard value `0`. -/
theorem averagingTransfer_coverFin2_apply (k : ℕ) (σ : (toSSet.obj (TopCat.of PUnit.{1})) _⦋k⦌)
    (τ : {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ}) :
    averagingTransfer coverFin2 k (Finsupp.single σ 1) τ.1 = 1 / 2 := by
  have : Finite {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ} :=
    Nat.finite_of_card_ne_zero (by rw [natCard_fiber_coverFin2]; norm_num)
  let _ := Fintype.ofFinite {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋k⦌ //
      (toSSet.map coverFin2).app (op ⦋k⦌) τ = σ}
  rw [averagingTransfer, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    natCard_fiber_coverFin2, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem τ (Finset.mem_univ τ) fun b _ hb =>
      Finsupp.single_eq_of_ne' fun h => hb (Subtype.ext h),
    Finsupp.single_eq_same, smul_eq_mul, mul_one]
  norm_num

theorem averagingTransfer_coverFin2_const (k : ℕ) :
    averagingTransfer coverFin2 k
        (Finsupp.single (toSSetObjEquiv _ _ |>.symm (ContinuousMap.const _ PUnit.unit)) 1)
        (toSSetObjEquiv _ _ |>.symm (ContinuousMap.const _ (0 : Fin 2))) = 1 / 2 :=
  averagingTransfer_coverFin2_apply k _ ⟨_, ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

end TopCat

namespace TopCat

/-- Guard for `liftSimplex`: the chosen lift is a lift, `q ∘ τ̃ = τ`, and it starts at the chosen
preimage of `τ(e₀)`, for every covering `q` and every simplex `τ`. -/
theorem liftSimplex_lifts {X N : TopCat.{0}} (q : C(X, N)) (hq : IsCoveringMap q)
    (hs : Function.Surjective q) {k : ℕ} (τ : (toSSet.obj N) _⦋k⦌) :
    q.comp (X.toSSetObjEquiv _ (liftSimplex q hq hs τ)) = N.toSSetObjEquiv _ τ ∧
      X.toSSetObjEquiv _ (liftSimplex q hq hs τ) (stdSimplex.vertex 0) =
        (hs (N.toSSetObjEquiv _ τ (stdSimplex.vertex 0))).choose := by
  have := (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  have := (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  have h := Exists.choose_spec (ExistsUnique.exists
    (hq.existsUnique_continuousMap_lifts (N.toSSetObjEquiv _ τ) (stdSimplex.vertex 0) _
      (hs _).choose_spec))
  rw [liftSimplex, Equiv.apply_symm_apply]
  exact ⟨ContinuousMap.ext fun t => congrFun h.2 t, h.1⟩

/-- The constant `k`-simplex at `x`. -/
abbrev constSimplex (X : TopCat.{0}) (k : ℕ) (x : X) : X.SimplexSpace k :=
  ContinuousMap.const _ x

/-- The real line. -/
abbrev realLine : TopCat.{0} := TopCat.of ℝ

/-- The `1`-simplex `t ↦ t₁` of `ℝ`: the segment from `0` (vertex `0`) to `1` (vertex `1`). -/
abbrev segment01 : realLine.SimplexSpace 1 :=
  ⟨fun t => t.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- Simplex spaces of a Hausdorff space are Hausdorff. -/
instance (X : TopCat.{0}) [T2Space X] (k : ℕ) : T2Space (X.SimplexSpace k) :=
  inferInstanceAs (T2Space C(stdSimplex ℝ (Fin (k + 1)), X))

/-- Faces of a constant simplex are constant. -/
theorem simplexFace_constSimplex (X : TopCat.{0}) {k : ℕ} (i : Fin (k + 2)) (x : X) :
    simplexFace i (constSimplex X (k + 1) x) = constSimplex X k x :=
  ContinuousMap.ext fun _ => rfl

/-- The generator of ℤ/2 is its own inverse. -/
theorem genC2_inv : genC2⁻¹ = genC2 := by decide

/-- Token agreement (`Finsupp.linearCombination`): the Dirac chain is the source's `Σ aᵢ δ_{σᵢ}`,
Mathlib's `Finsupp.sum` of `aᵢ • δ_{σᵢ}`. -/
theorem diracChain_eq_sum (X : TopCat.{0}) (k : ℕ) (c : X.RealSingularChain k) :
    X.diracChain k c = c.sum fun σ a =>
      a • (Measure.dirac (show X.SimplexSpace k from X.toSSetObjEquiv _ σ)).toSignedMeasure :=
  Finsupp.linearCombination_apply ℝ c

/-- Every point of `Δ⁰` is its vertex. -/
theorem stdSimplex_fin_one_eq (t : stdSimplex ℝ (Fin 1)) : t = stdSimplex.vertex 0 :=
  Subsingleton.elim _ _

/-- The faces of the segment: `d₀ = const 1` (the endpoint), `d₁ = const 0` (the start). -/
theorem simplexFace_segment01 :
    simplexFace (X := realLine) 0 segment01 = constSimplex realLine 0 1 ∧
      simplexFace (X := realLine) 1 segment01 = constSimplex realLine 0 0 := by
  constructor <;>
  · refine ContinuousMap.ext fun t => ?_
    rw [stdSimplex_fin_one_eq t]
    change (stdSimplex.map _ (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) : stdSimplex ℝ (Fin 2)) _ = _
    rw [stdSimplex.map_vertex]
    first
    | rw [show (SimplexCategory.δ (n := 0) 0 : ⦋0⦌ ⟶ ⦋1⦌) 0 = 1 from rfl]; simp [constSimplex]
    | rw [show (SimplexCategory.δ (n := 0) 1 : ⦋0⦌ ⟶ ⦋1⦌) 0 = 0 from rfl]; simp [constSimplex]

/-- The two endpoints of the segment are different `0`-simplices. -/
theorem constSimplex_one_ne_zero : constSimplex realLine 0 1 ≠ constSimplex realLine 0 0 := fun h =>
  one_ne_zero (congrArg (fun σ : realLine.SimplexSpace 0 =>
    (show C(stdSimplex ℝ (Fin 1), ℝ) from σ) (stdSimplex.vertex 0)) h)

/-- A Dirac mass is a measure chain (it is supported on one simplex). -/
theorem dirac_mem_measureChains (X : TopCat.{0}) {k : ℕ} (σ : X.SimplexSpace k) :
    (Measure.dirac σ).toSignedMeasure ∈ X.measureChains k :=
  ⟨{σ}, isCompact_singleton, fun _ hs hd =>
    dirac_toSignedMeasure_apply_of_notMem hs (Set.disjoint_singleton_right.1 hd)⟩

/-- The boundary of a Dirac mass is the alternating sum of the Dirac masses at its faces. -/
theorem measureBoundary_dirac (X : TopCat.{0}) (k : ℕ) (σ : X.SimplexSpace (k + 1)) :
    X.measureBoundary k (Measure.dirac σ).toSignedMeasure =
      ∑ i : Fin (k + 2),
        ((-1 : ℝ) ^ (i : ℕ)) • (Measure.dirac (simplexFace i σ)).toSignedMeasure := by
  simp only [measureBoundary, LinearMap.sum_apply, LinearMap.smul_apply, VectorMeasure.mapₗ_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_dirac_toSignedMeasure (simplexFace i).continuous.measurable]

/-- A Dirac signed measure has mass `1` at its point. -/
theorem dirac_toSignedMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) : (Measure.dirac a).toSignedMeasure {a} = 1 := by
  simp [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton a), Measure.real]

/-- A finite measure is the total variation of its signed measure. -/
theorem totalVariation_toSignedMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] : μ.toSignedMeasure.totalVariation = μ := by
  have h : μ.toSignedMeasure.toJordanDecomposition = ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [SignedMeasure.totalVariation, h]

/-- The total variation of `δ_a - δ_b` is `δ_a + δ_b` for `a ≠ b`. -/
theorem totalVariation_dirac_sub_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {a b : α} (h : a ≠ b) :
    ((Measure.dirac a).toSignedMeasure - (Measure.dirac b).toSignedMeasure).totalVariation =
      Measure.dirac a + Measure.dirac b := by
  have hms : Measure.dirac a ⟂ₘ Measure.dirac b :=
    ⟨{b}, measurableSet_singleton b,
      by simp [Measure.dirac_apply' _ (measurableSet_singleton b), h],
      by simp [Measure.dirac_apply' _ (measurableSet_singleton b).compl]⟩
  have hj : ((Measure.dirac a).toSignedMeasure -
      (Measure.dirac b).toSignedMeasure).toJordanDecomposition = ⟨_, _, hms⟩ :=
    SignedMeasure.toJordanDecomposition_eq rfl
  simp [SignedMeasure.totalVariation, hj]

/-- Test (`measureBoundary`): `∂ δ_{[0,1]} = δ_{1} - δ_{0}` in `C₀(ℝ)`. -/
theorem measureBoundary_dirac_segment01 :
    (TopCat.of ℝ).measureBoundary 0
        (Measure.dirac (show (TopCat.of ℝ).SimplexSpace 1 from
          ⟨fun t => t.1 1, (continuous_apply 1).comp continuous_subtype_val⟩)).toSignedMeasure =
      (Measure.dirac (show (TopCat.of ℝ).SimplexSpace 0 from
          ContinuousMap.const _ (1 : TopCat.of ℝ))).toSignedMeasure -
        (Measure.dirac (show (TopCat.of ℝ).SimplexSpace 0 from
          ContinuousMap.const _ (0 : TopCat.of ℝ))).toSignedMeasure := by
  show realLine.measureBoundary 0 (Measure.dirac segment01).toSignedMeasure =
    (Measure.dirac (constSimplex realLine 0 1)).toSignedMeasure -
      (Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure
  rw [measureBoundary_dirac, Fin.sum_univ_two, simplexFace_segment01.1, simplexFace_segment01.2]
  simp [sub_eq_add_neg]
  exact neg_one_smul ℝ (_ : SignedMeasure (realLine.SimplexSpace 0))

/-- Test (`measureChainNorm`): `‖∂ δ_{[0,1]}‖ = ‖δ_1 - δ_0‖ = 2`, although its total mass is
`0`: the norm is the total variation, not the mass. -/
theorem measureChainNorm_measureBoundary_segment01 :
    measureChainNorm ((TopCat.of ℝ).measureBoundary 0
        (Measure.dirac (show (TopCat.of ℝ).SimplexSpace 1 from
          ⟨fun t => t.1 1, (continuous_apply 1).comp continuous_subtype_val⟩)).toSignedMeasure) =
      2 := by
  show measureChainNorm
    (realLine.measureBoundary 0 (Measure.dirac segment01).toSignedMeasure) = 2
  rw [measureBoundary_dirac_segment01, measureChainNorm,
    totalVariation_dirac_sub_dirac constSimplex_one_ne_zero]
  simp only [Measure.add_apply, measure_univ]
  norm_num

/-- Test (`measureChains`): on `ℕ`, `δ_{const 0}` is a measure chain and the finite measure
`Σ 2⁻ⁿ δ_{const n}` without compact support is not. -/
theorem measureChains_nat_test :
    (Measure.dirac (constSimplexNat 0)).toSignedMeasure ∈ (TopCat.of ℕ).measureChains 0 ∧
      geomDiracNat.toSignedMeasure ∉ (TopCat.of ℕ).measureChains 0 :=
  ⟨dirac_mem_measureChains _ _, toSignedMeasure_geomDiracNat_notMem_measureChains⟩

/-- Test (`measureCycles`): in degree `1` on `ℝ`, `δ` of a constant `1`-simplex is a measure
cycle and `δ_{[0,1]}` is not. -/
theorem measureCycles_one_test :
    (Measure.dirac (constSimplex realLine 1 0)).toSignedMeasure ∈ realLine.measureCycles 1 ∧
      (Measure.dirac segment01).toSignedMeasure ∉ realLine.measureCycles 1 := by
  refine ⟨Submodule.mem_inf.2 ⟨dirac_mem_measureChains _ _, LinearMap.mem_ker.2 ?_⟩, fun h => ?_⟩
  · rw [measureBoundary_dirac, Fin.sum_univ_two, simplexFace_constSimplex, simplexFace_constSimplex]
    simp
    exact (congrArg (_ + ·) (neg_one_smul ℝ _)).trans (add_neg_cancel _)
  · have h0 := congrArg (· {constSimplex realLine 0 1})
      (LinearMap.mem_ker.1 (Submodule.mem_inf.1 h).2)
    have hb : realLine.measureBoundary 0 (Measure.dirac segment01).toSignedMeasure =
        (Measure.dirac (constSimplex realLine 0 1)).toSignedMeasure -
          (Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure :=
      measureBoundary_dirac_segment01
    simp only [hb, sub_apply, dirac_toSignedMeasure_singleton,
      dirac_toSignedMeasure_apply_of_notMem (measurableSet_singleton _)
        (Set.mem_singleton_iff.not.2 constSimplex_one_ne_zero.symm)] at h0
    norm_num at h0

/-- Test (`measureBoundaries`): `δ_1 - δ_0 = ∂ δ_{[0,1]}` is a measure boundary in degree `0`
on `ℝ`; `δ_0` (mass `1`) is not. -/
theorem measureBoundaries_zero_test :
    (Measure.dirac (constSimplex realLine 0 1)).toSignedMeasure -
        (Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure ∈ realLine.measureBoundaries 0 ∧
      (Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure ∉
        realLine.measureBoundaries 0 := by
  refine ⟨Submodule.mem_map.2 ⟨_, dirac_mem_measureChains _ segment01,
    measureBoundary_dirac_segment01⟩, fun h => ?_⟩
  obtain ⟨ν, -, hν⟩ := Submodule.mem_map.1 h
  have h0 := congrArg (· Set.univ) hν
  simp only [measureBoundary_apply_univ, dirac_toSignedMeasure_univ] at h0
  norm_num at h0

/-- The vertex `x` of `ℝ` as a singular `0`-simplex. -/
abbrev realPt (x : ℝ) : (toSSet.obj realLine) _⦋0⦌ :=
  (realLine.toSSetObjEquiv _).symm (constSimplex realLine 0 x)

/-- The class `[c • [0]] ∈ H₀(ℝ; ℝ)`, i.e. `pointClass realLine (realPt 0) c`, written out. -/
abbrev realPtClass (c : ℝ) : realLine.RealSingularHomology 0 :=
  RealSingularHomology.mk ⟨Finsupp.single (realPt 0) c, Submodule.mem_top⟩

/-- The Dirac chain of `c • [x]` is `c δ_{const x}`. -/
theorem diracChain_single_realPt (x c : ℝ) :
    realLine.diracChain 0 (Finsupp.single (realPt x) c) =
      c • (Measure.dirac (constSimplex realLine 0 x)).toSignedMeasure := by
  rw [diracChain, Finsupp.linearCombination_single, realPt]
  congr 2

/-- Test (`diracChain`): the Dirac chain of the singular chain `[1] - [0]` on `ℝ` is
`δ_1 - δ_0` (nonzero, although its coefficients sum to `0`). -/
theorem diracChain_realPt_sub :
    realLine.diracChain 0 (Finsupp.single (realPt 1) 1 - Finsupp.single (realPt 0) 1) =
      (Measure.dirac (constSimplex realLine 0 1)).toSignedMeasure -
        (Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure := by
  rw [map_sub, diracChain_single_realPt, diracChain_single_realPt, one_smul, one_smul]

/-- Test (`IsMeasureRepresentative`): on `ℝ`, `δ_1` represents `[0] ∈ H₀(ℝ; ℝ)` (it differs from
the Dirac chain `δ_0` by the measure boundary `∂ δ_{[0,1]}`), and does not represent `2 [0]`. -/
theorem isMeasureRepresentative_realLine_test :
    IsMeasureRepresentative (Measure.dirac (show (TopCat.of ℝ).SimplexSpace 0 from
          ContinuousMap.const _ (1 : TopCat.of ℝ))).toSignedMeasure
        (RealSingularHomology.mk ⟨Finsupp.single (((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌)).symm
          (show (TopCat.of ℝ).SimplexSpace 0 from ContinuousMap.const _ (0 : TopCat.of ℝ))) 1,
          Submodule.mem_top⟩) ∧
      ¬ IsMeasureRepresentative (Measure.dirac (show (TopCat.of ℝ).SimplexSpace 0 from
          ContinuousMap.const _ (1 : TopCat.of ℝ))).toSignedMeasure
        (RealSingularHomology.mk ⟨Finsupp.single (((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌)).symm
          (show (TopCat.of ℝ).SimplexSpace 0 from ContinuousMap.const _ (0 : TopCat.of ℝ))) 2,
          Submodule.mem_top⟩) := by
  show IsMeasureRepresentative (Measure.dirac (constSimplex realLine 0 1)).toSignedMeasure
      (realPtClass 1) ∧
    ¬ IsMeasureRepresentative (Measure.dirac (constSimplex realLine 0 1)).toSignedMeasure
      (realPtClass 2)
  refine ⟨⟨dirac_mem_measureChains _ _,
    ⟨_, mem_realSingularCycles_zero _ (Finsupp.single (realPt 0) 1)⟩, rfl, ?_⟩, fun h => ?_⟩
  · change _ - realLine.diracChain 0 (Finsupp.single (realPt 0) 1) ∈ _
    rw [diracChain_single_realPt, one_smul]
    exact measureBoundaries_zero_test.1
  · have := abs_le_measureChainNorm realLine (realPt 0) 2 _ h
    rw [measureChainNorm_dirac] at this
    norm_num at this

/-- Test (`measureGromovNorm`): `‖2 [0]‖ = 2` in `H₀(ℝ; ℝ)`. -/
theorem measureGromovNorm_realLine_two :
    measureGromovNorm (realPtClass 2) = 2 := by
  have hn : measureChainNorm (realLine.diracChain 0 (Finsupp.single (realPt 0) 2)) = 2 := by
    have h2 : (2 : ℝ) • (Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure =
        ((2 : NNReal) • Measure.dirac (constSimplex realLine 0 0)).toSignedMeasure := by
      rw [Measure.toSignedMeasure_smul, NNReal.smul_def]
      norm_num
    rw [diracChain_single_realPt, h2, measureChainNorm, totalVariation_toSignedMeasure]
    simp only [Measure.smul_apply, measure_univ]
    norm_num
  have hbdd : BddBelow (Set.range
      fun μ : {μ // IsMeasureRepresentative μ (realPtClass 2)} =>
        measureChainNorm μ.1) := ⟨0, by rintro _ ⟨μ, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have : Nonempty {μ // IsMeasureRepresentative μ (realPtClass 2)} :=
    ⟨⟨_, represents_pointClass realLine (realPt 0) 2⟩⟩
  rw [measureGromovNorm]
  refine le_antisymm ((ciInf_le hbdd ⟨_, represents_pointClass realLine (realPt 0) 2⟩).trans_eq hn)
    (le_ciInf fun μ => ?_)
  have := abs_le_measureChainNorm realLine (realPt 0) 2 μ.1 μ.2
  rwa [abs_two] at this

/-- Test (`SimplexSpace`): `C(Δ¹, ℤ/2)` has exactly two points (a simplex is connected, so its
maps to the discrete `ℤ/2` are the two constants). -/
theorem natCard_simplexSpace_spaceC2 : Nat.card (spaceC2.SimplexSpace 1) = 2 := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  let e : spaceC2.SimplexSpace 1 ≃ C2 :=
    { toFun := fun σ => (show C(stdSimplex ℝ (Fin 2), spaceC2) from σ) (stdSimplex.vertex 0)
      invFun := fun x => constSimplex spaceC2 1 x
      left_inv := fun σ => ContinuousMap.ext fun _ => by
        exact PreconnectedSpace.constant ‹_›
          (show C(stdSimplex ℝ (Fin 2), spaceC2) from σ).continuous
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- Test (`smear`): over `G = ℤ/2`, `Γ = ⊥`, `F = G`, `μ = 2 · count`, `p = id`, the constant
`0`-simplex at `1` smears to `2 (δ_{const 1} + δ_{const g})`. -/
theorem smear_bot_univ_const_one :
    smear μ2 ⊥ Set.univ isFundamentalDomain_univ (ContinuousMap.id spaceC2)
        (constSimplex spaceC2 0 1) =
      (2 : ℝ≥0∞) • (Measure.dirac (constSimplex spaceC2 0 1) +
        Measure.dirac (constSimplex spaceC2 0 genC2)) := by
  rw [smear_bot_univ]
  congr 3

/-- The vertex `x` of `ℤ/2` as a singular `0`-simplex. -/
abbrev ptC2 (x : C2) : (toSSet.obj spaceC2) _⦋0⦌ :=
  (spaceC2.toSSetObjEquiv _).symm (constSimplex spaceC2 0 x)

/-- Test (`smearChain`): over `Γ = ⊥`, `F = G = ℤ/2`, the chain `[1]` smears to a measure of
total mass `μ(F) = 4`. -/
theorem smearChain_bot_univ_apply_univ :
    smearChain μ2 ⊥ Set.univ isFundamentalDomain_univ (ContinuousMap.id spaceC2) 0
      (Finsupp.single (ptC2 1) 1) Set.univ = 4 := by
  have hm : smear μ2 ⊥ Set.univ isFundamentalDomain_univ (ContinuousMap.id spaceC2)
      (show spaceC2.SimplexSpace 0 from spaceC2.toSSetObjEquiv _ (ptC2 1)) Set.univ = 4 := by
    rw [smear_bot_univ]
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    erw [Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
    norm_num
  rw [smearChain, Finsupp.linearCombination_single, one_smul]
  exact (@toSignedMeasure_univ_of_eq _ _ _ (Measure.isFiniteMeasure_map _ _) _ hm).trans
    (by norm_num)

/-- Translation by the generator of `ℤ/2`, a (one-sheeted) covering of `ℤ/2`. -/
abbrev transC2 : C(spaceC2, spaceC2) :=
  ⟨(genC2 • ·), continuous_const_smul genC2⟩

/-- The translation is surjective. -/
theorem transC2_surjective : Function.Surjective transC2 :=
  fun x => ⟨genC2⁻¹ • x, smul_inv_smul genC2 x⟩

/-- The translation is a covering map (of discrete spaces). -/
theorem isCoveringMap_transC2 : IsCoveringMap transC2 :=
  IsCoveringMap.of_discreteTopology _

/-- Test (`liftSimplex`): lifting `const 1` through `x ↦ g x` gives `const g` (`g⁻¹ = g`), not
the simplex itself. -/
theorem liftSimplex_transC2 :
    spaceC2.toSSetObjEquiv _
        (liftSimplex transC2 isCoveringMap_transC2 transC2_surjective (ptC2 1)) =
      constSimplex spaceC2 0 genC2 := by
  have h := (liftSimplex_lifts transC2 isCoveringMap_transC2 transC2_surjective (ptC2 1)).1.trans
    (Equiv.apply_symm_apply _ _)
  refine ContinuousMap.ext fun t => ?_
  have ht : genC2 * _ = 1 := congrArg (fun f : C(stdSimplex ℝ (Fin 1), spaceC2) => f t) h
  exact (eq_inv_of_mul_eq_one_right ht).trans genC2_inv

/-- Test (`smearBetween`): with `q = (g • ·) : ℤ/2 → ℤ/2`, `Γ = G`, `F = {1}`, `p = id`, the chain
`[1]` is lifted to `[g]` and smeared to `2 δ_{const g}` (`smearChain` would give
`2 δ_{const 1}`). -/
theorem smearBetween_transC2 :
    smearBetween μ2 ⊤ {1} isFundamentalDomain_one transC2 isCoveringMap_transC2 transC2_surjective
        (ContinuousMap.id spaceC2) 0 (Finsupp.single (ptC2 1) 1) =
      (2 : ℝ) • (Measure.dirac (constSimplex spaceC2 0 genC2)).toSignedMeasure := by
  rw [smearBetween, LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    smearChain_eq_two_smul_diracChain, LinearMap.smul_apply, diracChain,
    Finsupp.linearCombination_single, one_smul]
  congr 3
  exact liftSimplex_transC2

/-- The `0`-form `x ↦ x` on `ℝ`. -/
abbrev idForm0 : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) x

/-- `x ↦ x` is not translation-invariant. -/
theorem idForm0_notMem_invariantForms :
    idForm0 ∉ MulAction.invariantForms (Multiplicative ℝ) ℝ 0 := fun h => by
  have := congrArg (fun w => w (Fin.elim0 : Fin 0 → ℝ))
    (congrFun (eq_const_of_mem_invariantForms idForm0 h) 1)
  simp [idForm0] at this

/-- Test (`invariantForms`): for translations of `ℝ`, the constant `0`-form `1` is invariant and
`x ↦ x` is not. -/
theorem invariantForms_zero_test :
    one0 ∈ MulAction.invariantForms (Multiplicative ℝ) ℝ 0 ∧
      idForm0 ∉ MulAction.invariantForms (Multiplicative ℝ) ℝ 0 :=
  ⟨⟨contDiff_const, fun _ _ => compContinuousLinearMapₗ_fin0 _ _⟩,
    idForm0_notMem_invariantForms⟩

/-- Test (`InvariantCohomology`): `H¹_G(ℝ) ≠ 0` for translations: the class of `dx` is nonzero. -/
theorem nontrivial_invariantCohomology_one :
    Nontrivial (MulAction.InvariantCohomology (Multiplicative ℝ) ℝ 1) := by
  refine ⟨⟨⟨_, Submodule.mem_map_of_mem dx_closed_not_invariantExact.1⟩, 0, fun h => ?_⟩⟩
  have h0 : (MulAction.invariantExactForms (Multiplicative ℝ) ℝ 1).mkQ dx = 0 :=
    congrArg Subtype.val h
  exact dx_closed_not_invariantExact.2 ((Submodule.Quotient.mk_eq_zero _).1 h0)

/-- Unfolding of `invariantClosedForms` (`LinearMap.ker` of `d`): the closed invariant forms are
the invariant forms `w` with `dw = 0`; exercised on an explicit instance by
`invariantClosedForms_zero_test` (trivial group, `x ↦ x`). -/
theorem mem_invariantClosedForms_iff {G : Type*} [Group G] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MulAction G E] {k : ℕ} (w : E → E [⋀^Fin k]→L[ℝ] ℝ) :
    w ∈ MulAction.invariantClosedForms G E k ↔
      w ∈ MulAction.invariantForms G E k ∧ extDeriv w = 0 := by
  constructor
  · rintro ⟨⟨w, hw⟩, hd, rfl⟩
    exact ⟨hw, LinearMap.mem_ker.1 hd⟩
  · rintro ⟨hw, hd⟩
    exact ⟨⟨w, hw⟩, LinearMap.mem_ker.2 hd, rfl⟩

/-- The trivial subgroup of the translations of `ℝ`: every form is invariant under it. -/
abbrev trivTrans : Subgroup (Multiplicative ℝ) := ⊥

/-- `x ↦ x` is a smooth `0`-form. -/
theorem contDiff_idForm0 : ContDiff ℝ ∞ idForm0 := by
  have h : idForm0 = fun x : ℝ => x • ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ) :=
    funext fun x => ContinuousAlternatingMap.ext fun v => by simp [idForm0]
  rw [h]
  exact contDiff_id.smul contDiff_const

/-- `x ↦ x` is invariant under the trivial group. -/
theorem idForm0_mem_invariantForms_trivTrans :
    idForm0 ∈ MulAction.invariantForms trivTrans ℝ 0 := by
  refine ⟨contDiff_idForm0, fun g x => ?_⟩
  rw [compContinuousLinearMapₗ_fin0]
  obtain ⟨g, hg⟩ := g
  rw [Subgroup.mem_bot] at hg
  subst hg
  exact congrArg idForm0 (one_smul (Multiplicative ℝ) x)

/-- `d(x) = dx` on `ℝ`. -/
theorem extDeriv_idForm0 : extDeriv idForm0 = dx := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply ((contDiff_idForm0.differentiable (by simp)).differentiableAt)]
  simp [idForm0, dx]

/-- The invariant `1`-form `dx` on `ℝ` (the form `dx` above, written out). -/
abbrev dxForm : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

/-- Test (`invariantExtDeriv`): for the trivial group acting on `ℝ`, `d` sends the invariant
`0`-form `x ↦ x` to `dx ≠ 0`. -/
theorem invariantExtDeriv_trivTrans_idForm0 :
    MulAction.invariantExtDeriv trivTrans ℝ 0 ⟨idForm0, idForm0_mem_invariantForms_trivTrans⟩ =
      dxForm ∧ dxForm ≠ 0 := by
  refine ⟨extDeriv_idForm0, fun h => ?_⟩
  have := congrArg (fun w => w 0 ![1]) h
  simp at this

/-- Test (`invariantClosedForms`): for translations of `ℝ`, `1` is a closed invariant `0`-form and
`x ↦ x` is not; for the trivial group, `x ↦ x` is invariant but not closed (`d(x) = dx ≠ 0`), so
the kernel of `d` is exercised, not only invariance. -/
theorem invariantClosedForms_zero_test :
    one0 ∈ MulAction.invariantClosedForms (Multiplicative ℝ) ℝ 0 ∧
      idForm0 ∉ MulAction.invariantClosedForms (Multiplicative ℝ) ℝ 0 ∧
      idForm0 ∈ MulAction.invariantForms trivTrans ℝ 0 ∧
      idForm0 ∉ MulAction.invariantClosedForms trivTrans ℝ 0 := by
  refine ⟨invariantCohomology_zero_translation.2.1, fun h => ?_,
    idForm0_mem_invariantForms_trivTrans, fun h => ?_⟩
  · obtain ⟨⟨w, hw⟩, -, hw'⟩ := Submodule.mem_map.1 h
    exact idForm0_notMem_invariantForms (hw' ▸ hw)
  · exact invariantExtDeriv_trivTrans_idForm0.2
      (extDeriv_idForm0.symm.trans ((mem_invariantClosedForms_iff idForm0).1 h).2)

/-- Test (`invariantExactForms`): `dx` is invariantly exact for the trivial group (`dx = d(x)`)
but not for the translations of `ℝ` (the invariant `0`-forms are constants). -/
theorem invariantExactForms_one_test :
    (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
          (ContinuousLinearMap.id ℝ ℝ) : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) ∈
        MulAction.invariantExactForms (⊥ : Subgroup (Multiplicative ℝ)) ℝ 1 ∧
      (fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
          (ContinuousLinearMap.id ℝ ℝ) : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ) ∉
        MulAction.invariantExactForms (Multiplicative ℝ) ℝ 1 :=
  show dxForm ∈ MulAction.invariantExactForms trivTrans ℝ 1 ∧
    dxForm ∉ MulAction.invariantExactForms (Multiplicative ℝ) ℝ 1 from
  ⟨LinearMap.mem_range.2 ⟨_, invariantExtDeriv_trivTrans_idForm0.1⟩,
    dx_closed_not_invariantExact.2⟩

/-- The vertex `i` of `Fin 2` as a singular `0`-simplex. -/
abbrev finPt (i : Fin 2) : (toSSet.obj (TopCat.of (Fin 2))) _⦋0⦌ :=
  ((TopCat.of (Fin 2)).toSSetObjEquiv _).symm (ContinuousMap.const _ i)

/-- The point as a singular `0`-simplex. -/
abbrev ptPUnit : (toSSet.obj (TopCat.of PUnit.{1})) _⦋0⦌ :=
  ((TopCat.of PUnit.{1}).toSSetObjEquiv _).symm (ContinuousMap.const _ PUnit.unit)

/-- The two-sheeted cover `Fin 2 → pt` (`coverFin2` above, written out). -/
abbrev collapseFin2 : TopCat.of (Fin 2) ⟶ TopCat.of PUnit.{1} :=
  TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩

/-- Test (`averagingTransfer`): for the two-sheeted cover `Fin 2 → pt`, the transfer of the point
has coefficient `1/2` on each lift. -/
theorem averagingTransfer_collapseFin2_apply :
    averagingTransfer
        (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩ :
          TopCat.of (Fin 2) ⟶ TopCat.of PUnit.{1}) 0
        (Finsupp.single (((TopCat.of PUnit.{1}).toSSetObjEquiv _).symm
          (ContinuousMap.const _ PUnit.unit)) 1)
        (((TopCat.of (Fin 2)).toSSetObjEquiv _).symm (ContinuousMap.const _ (0 : Fin 2))) =
      1 / 2 := by
  show averagingTransfer collapseFin2 0 (Finsupp.single ptPUnit 1) (finPt 0) = 1 / 2
  classical
  have hmem (τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋0⦌) :
      (toSSet.map collapseFin2).app (op ⦋0⦌) τ = ptPUnit :=
    ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  let e : {τ : (toSSet.obj (TopCat.of (Fin 2))) _⦋0⦌ //
      (toSSet.map collapseFin2).app (op ⦋0⦌) τ = ptPUnit} ≃ Fin 2 :=
    { toFun := fun τ => (TopCat.of (Fin 2)).toSSetObjEquiv _ τ.1 (stdSimplex.vertex 0)
      invFun := fun i => ⟨finPt i, hmem _⟩
      left_inv := fun τ => Subtype.ext (((TopCat.of (Fin 2)).toSSetObjEquiv _).injective
        (ContinuousMap.ext fun t => by
          obtain rfl : t = stdSimplex.vertex 0 := stdSimplex_fin_one_eq t
          simp [finPt]))
      right_inv := fun i => by simp [finPt] }
  let _ := Fintype.ofEquiv _ e.symm
  rw [averagingTransfer, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, Finset.sum_eq_single ⟨finPt 0, hmem _⟩]
  · simp
  · intro τ _ hτ
    rw [Finsupp.single_apply, if_neg fun h => hτ (Subtype.ext h)]
  · simp

/-- Outside the regime (`invariantForms`): for the group `Equiv.Perm ℝ` of all permutations of
`ℝ`, acting by evaluation, every invariant form of degree `k + 1` is `0`. The transposition of
`x` and `x + 1` sends `x` to `x + 1` and fixes every other point near `x`, so it is not continuous
at `x`; there `fderiv` takes the value `0`, and the invariance clause at `x` reads
`w x = w (x + 1) ∘ 0 = 0`. (For translations of `ℝ` the form `dx` is invariant and not `0`:
`dx_closed_not_invariantExact`.) -/
theorem invariantForms_perm_succ_eq_bot (k : ℕ) :
    MulAction.invariantForms (Equiv.Perm ℝ) ℝ (k + 1) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w hw => funext fun x => ?_
  have hnd : ¬ DifferentiableAt ℝ (fun y : ℝ => Equiv.swap x (x + 1) • y) x := by
    intro hd
    have h1 : Filter.Tendsto (fun y : ℝ => Equiv.swap x (x + 1) • y)
        (nhdsWithin x ({x}ᶜ : Set ℝ)) (nhds (x + 1)) := by
      have h0 : Filter.Tendsto (fun y : ℝ => Equiv.swap x (x + 1) • y)
          (nhdsWithin x ({x}ᶜ : Set ℝ)) (nhds (Equiv.swap x (x + 1) • x)) :=
        hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [Equiv.Perm.smul_def, Equiv.swap_apply_left] at h0
      exact h0
    have h2 : Filter.Tendsto (fun y : ℝ => Equiv.swap x (x + 1) • y)
        (nhdsWithin x ({x}ᶜ : Set ℝ)) (nhds x) := by
      have hne : ∀ᶠ y in nhdsWithin x ({x}ᶜ : Set ℝ), y ≠ x + 1 :=
        mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (by simp))
      have hev : (id : ℝ → ℝ) =ᶠ[nhdsWithin x ({x}ᶜ : Set ℝ)]
          fun y : ℝ => Equiv.swap x (x + 1) • y := by
        filter_upwards [self_mem_nhdsWithin, hne] with y hy hy'
        exact (Equiv.swap_apply_of_ne_of_ne hy hy').symm
      exact (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).congr' hev
    exact absurd (tendsto_nhds_unique h2 h1) (by simp)
  have h := hw.2 (Equiv.swap x (x + 1)) x
  rw [fderiv_zero_of_not_differentiableAt hnd] at h
  refine h.symm.trans (ContinuousAlternatingMap.ext fun v => ?_)
  simp only [ContinuousAlternatingMap.compContinuousLinearMapₗ_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact ((w _).map_coord_zero (0 : Fin (k + 1)) (by simp)).trans (by simp)

end TopCat

end

namespace GromovNormMeasureSanity

open CategoryTheory Simplicial Opposite MeasureTheory
open scoped ContDiff

/-- The reflection `x ↦ -x`, the action of `-1 ∈ ℤˣ` on `ℝ`, has derivative `-id`. -/
lemma fderiv_reflection (x : ℝ) :
    fderiv ℝ (fun y : ℝ => (-1 : ℤˣ) • y) x = -ContinuousLinearMap.id ℝ ℝ := by
  have h : (fun y : ℝ => (-1 : ℤˣ) • y) = fun y => -y := funext fun y => by simp
  rw [h]
  exact ((hasFDerivAt_id x).neg).fderiv

/-- The invariant `1`-forms `f dx` on `ℝ` (`MulAction.invariantForms`): for the translations, whose
derivative is the identity, `f` is constant; for the reflection group `ℤˣ = {±1}`, whose element
`-1` has derivative `-id`, `f` is smooth and odd (so `x dx` is invariant and `dx` is not).

Domain of the second conjunct: the action of `{±1}` on `ℝ` is not transitive. Both elements act
by smooth maps (the pull-back by `-id`, a diffeomorphism), which is within the setting declared
in the module header; this does not say whether a source asks the action to be transitive. -/
theorem smul_dx_mem_invariantForms_iff (f : ℝ → ℝ) :
    ((fun x : ℝ => f x • TopCat.dx x) ∈ MulAction.invariantForms (Multiplicative ℝ) ℝ 1 ↔
        ∃ c, ∀ x, f x = c) ∧
      ((fun x : ℝ => f x • TopCat.dx x) ∈ MulAction.invariantForms ℤˣ ℝ 1 ↔
        ContDiff ℝ ∞ f ∧ ∀ x, f (-x) = -f x) := by
  unfold TopCat.dx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨-, hinv⟩
    refine ⟨f 0, fun x => ?_⟩
    have h1 := hinv (Multiplicative.ofAdd x) 0
    rw [TopCat.fderiv_translation] at h1
    have h2 := congrArg (fun w => w ![1]) h1
    have h3 : Multiplicative.ofAdd x • (0 : ℝ) = x := add_zero x
    simpa [h3] using h2
  · rintro ⟨c, hc⟩
    obtain rfl : f = fun _ => c := funext hc
    refine ⟨contDiff_const, fun g x => ?_⟩
    rw [TopCat.fderiv_translation]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp
  · rintro ⟨hsm, hinv⟩
    refine ⟨?_, fun x => ?_⟩
    · have hf : f = ⇑(ContinuousAlternatingMap.apply ℝ ℝ ℝ ![(1 : ℝ)]) ∘
          fun x : ℝ => f x • TopCat.dx x := funext fun x => by simp [TopCat.dx]
      rw [hf]
      exact (ContinuousAlternatingMap.apply ℝ ℝ ℝ ![(1 : ℝ)]).contDiff.comp hsm
    · have h1 := hinv (-1) x
      rw [fderiv_reflection] at h1
      have h2 := congrArg (fun w => w ![1]) h1
      simp at h2
      linarith
  · rintro ⟨hsm, hodd⟩
    refine ⟨hsm.smul contDiff_const, fun g x => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · have h1 : (fun y : ℝ => (1 : ℤˣ) • y) = id := funext fun y => one_smul _ y
      rw [h1, fderiv_id, one_smul]
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp
    · rw [fderiv_reflection]
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp [hodd]

/-- On a Hausdorff space the Dirac chain of a singular chain `c` (`TopCat.diracChain`) has mass
`c σ` at the simplex `σ`: Dirac masses at distinct simplices do not interfere. -/
lemma diracChain_apply_singleton (X : TopCat.{0}) [T2Space X] (k : ℕ) (c : X.RealSingularChain k)
    (σ : (TopCat.toSSet.obj X) _⦋k⦌) :
    X.diracChain k c {(show X.SimplexSpace k from X.toSSetObjEquiv _ σ)} = c σ := by
  have key : ∀ (e : (TopCat.toSSet.obj X) _⦋k⦌ → X.SimplexSpace k), Function.Injective e →
      ∀ (c : (TopCat.toSSet.obj X) _⦋k⦌ →₀ ℝ) (i : (TopCat.toSSet.obj X) _⦋k⦌),
        Finsupp.linearCombination ℝ (fun j => (Measure.dirac (e j)).toSignedMeasure) c {e i} =
          c i := by
    intro e he c i
    classical
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_apply, ha, hb, Finsupp.add_apply]
    | single j a =>
      rw [Finsupp.linearCombination_single, smul_apply,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton _), Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton _), Finsupp.single_apply]
      by_cases h : j = i
      · subst h
        rw [Set.indicator_of_mem (Set.mem_singleton _), if_pos rfl]
        simp
      · rw [Set.indicator_of_notMem (fun h' => h (he (Set.mem_singleton_iff.1 h'))), if_neg h]
        simp
  rw [TopCat.diracChain]
  exact key (fun τ : (TopCat.toSSet.obj X) _⦋k⦌ =>
      (show X.SimplexSpace k from X.toSSetObjEquiv _ τ))
    (X.toSSetObjEquiv (op ⦋k⦌)).injective _ σ

/-- On a Hausdorff space a real singular chain whose Dirac chain `TopCat.diracChain k c` lies in
`TopCat.measureCycles` lies in `TopCat.realSingularCycles` (every chain in degree `0`, the kernel
of `∂` in positive degree). The row rests on the row `TopCat.measureBoundary_diracChain` above.
The Hausdorff hypothesis is used: it makes the points of the simplex spaces measurable. The
converse direction is not a row of this file. -/
theorem mem_realSingularCycles_of_diracChain_mem_measureCycles (X : TopCat.{0}) [T2Space X]
    (k : ℕ) (c : X.RealSingularChain k) (h : X.diracChain k c ∈ X.measureCycles k) :
    c ∈ X.realSingularCycles k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k =>
    have h0 : X.measureBoundary k (X.diracChain (k + 1) c) = 0 :=
      LinearMap.mem_ker.1 (Submodule.mem_inf.1 h).2
    rw [TopCat.measureBoundary_diracChain] at h0
    refine LinearMap.mem_ker.2 (Finsupp.ext fun σ => ?_)
    have hσ : X.diracChain k (X.realSingularBoundary k c)
        {(show X.SimplexSpace k from X.toSSetObjEquiv _ σ)} = X.realSingularBoundary k c σ :=
      diracChain_apply_singleton X k _ σ
    rw [← hσ, h0]
    rfl

/-- Closed case at the segment `[0, 1]` of `ℝ`, through `TopCat.diracChain`: the Dirac chain of
that one `1`-simplex is not a measure cycle (the second half of the statement
`TopCat.measureCycles_one_test` above, read through `diracChain`). -/
theorem diracChain_single_segment01_notMem_measureCycles :
    TopCat.realLine.diracChain 1 (Finsupp.single
      ((TopCat.realLine.toSSetObjEquiv (op ⦋1⦌)).symm TopCat.segment01) 1) ∉
    TopCat.realLine.measureCycles 1 := by
  have e : TopCat.realLine.diracChain 1 (Finsupp.single
      ((TopCat.realLine.toSSetObjEquiv (op ⦋1⦌)).symm TopCat.segment01) 1) =
      (Measure.dirac TopCat.segment01).toSignedMeasure := by
    rw [TopCat.diracChain, Finsupp.linearCombination_single, one_smul]
    congr 2
  rw [e]
  exact TopCat.measureCycles_one_test.2

/-- For a measurable orbit map `g ↦ p ∘ g ∘ σ`, `TopCat.smear` of `σ` has total mass `μ(F)`
(a computation rule of the construction; nothing is said here of when the orbit map is
measurable, of finiteness or of the support). -/
theorem smear_apply_univ_of_measurable {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G)
    (Γ : Subgroup G) (F : Set G) (hF : IsFundamentalDomain Γ F μ) {X M : TopCat.{0}}
    [MulAction G X] [ContinuousConstSMul G X] (p : C(X, M)) {k : ℕ} (σ : X.SimplexSpace k)
    (hσ : Measurable fun g : G => (show M.SimplexSpace k from
      p.comp ((⟨(g • ·), continuous_const_smul g⟩ : C(X, X)).comp σ))) :
    TopCat.smear μ Γ F hF p σ Set.univ = μ F :=
  (Measure.map_apply hσ MeasurableSet.univ).trans (Measure.restrict_apply_univ F)

/-- `ℤ/2`, written multiplicatively, with the discrete topology and the trivial σ-algebra.
OBJECT OF THIS TEST FILE ONLY: a group whose σ-algebra is too coarse for its action. -/
def CoarseC2 : Type := Multiplicative (ZMod 2)

/-- The group structure of `CoarseC2`. -/
instance : Group CoarseC2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

/-- Only `∅` and the whole group are measurable in `CoarseC2`. -/
instance : MeasurableSpace CoarseC2 := ⊥

/-- `CoarseC2` as a discrete space. -/
instance : TopologicalSpace CoarseC2 := ⊥

/-- `CoarseC2` is discrete. -/
instance : DiscreteTopology CoarseC2 := ⟨rfl⟩

/-- `CoarseC2` acts on itself by left multiplication. -/
instance : MulAction CoarseC2 (TopCat.of CoarseC2) := inferInstanceAs (MulAction CoarseC2 CoarseC2)

/-- The action is by continuous maps. -/
instance : ContinuousConstSMul CoarseC2 (TopCat.of CoarseC2) :=
  ⟨fun _ => continuous_of_discreteTopology⟩

/-- The whole group is a fundamental domain for its trivial subgroup. -/
lemma isFundamentalDomain_univ_coarseC2 :
    IsFundamentalDomain (⊥ : Subgroup CoarseC2) (Set.univ : Set CoarseC2)
      (Measure.dirac (1 : CoarseC2)) :=
  IsFundamentalDomain.mk' MeasurableSet.univ.nullMeasurableSet fun _ =>
    ⟨1, Set.mem_univ _, fun g _ => Subtype.ext (Subgroup.mem_bot.1 g.2)⟩

/-- For the trivial σ-algebra of `CoarseC2`, the Dirac mass gives mass `1` to every nonempty
set. -/
lemma dirac_coarseC2_of_nonempty {s : Set CoarseC2} (hs : s.Nonempty) :
    Measure.dirac (1 : CoarseC2) s = 1 := by
  obtain ⟨t, hst, ht, hμ⟩ := exists_measurable_superset (Measure.dirac (1 : CoarseC2)) s
  rcases MeasurableSpace.measurableSet_bot_iff.1 ht with rfl | rfl
  · exact absurd (Set.subset_empty_iff.1 hst) hs.ne_empty
  · rw [← hμ, measure_univ]

/-- The zero value of `TopCat.smear` (a conventional value, certified here): for `ℤ/2` with the
trivial σ-algebra acting on itself, `μ = δ₁`, `Γ = ⊥`, `F` the whole group and `p = id`, the
orbit map of the vertex `1` is not almost everywhere measurable, `Measure.map` of such a map is
the zero measure, and so `smear` of that vertex is `0` although `μ(F) = 1`. The docstring of
`TopCat.smear` states this convention. The object lies outside the class treated in the source
(a Lie group with its Borel sets) but inside the class declared here. -/
theorem smear_coarseC2_eq_zero_and_dirac_univ :
    TopCat.smear (Measure.dirac (1 : CoarseC2)) ⊥ Set.univ isFundamentalDomain_univ_coarseC2
          (ContinuousMap.id (TopCat.of CoarseC2))
          (show (TopCat.of CoarseC2).SimplexSpace 0 from ContinuousMap.const _ (1 : CoarseC2)) =
        0 ∧
      Measure.dirac (1 : CoarseC2) Set.univ = 1 := by
  refine ⟨?_, measure_univ⟩
  ·
    rw [TopCat.smear]
    refine Measure.map_of_not_aemeasurable fun hae => ?_
    obtain ⟨g', hg', hfg'⟩ := hae
    rw [Measure.restrict_univ] at hfg'
    have hconst : ∀ x, g' x = g' 1 := by
      intro x
      have hS : MeasurableSet (g' ⁻¹' {g' 1}) := hg' (measurableSet_singleton _)
      rcases MeasurableSpace.measurableSet_bot_iff.1 hS with h | h
      · exact absurd (show (1 : CoarseC2) ∈ g' ⁻¹' {g' 1} from rfl) (h ▸ Set.notMem_empty _)
      · exact (h ▸ Set.mem_univ x : x ∈ g' ⁻¹' {g' 1})
    have h0 := ae_iff.1 hfg'
    refine one_ne_zero ((dirac_coarseC2_of_nonempty ?_).symm.trans h0)
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h1 : ∀ a : CoarseC2, (show (TopCat.of CoarseC2).SimplexSpace 0 from
        (ContinuousMap.id (TopCat.of CoarseC2)).comp
          ((⟨(a • ·), continuous_const_smul a⟩ : C(TopCat.of CoarseC2, TopCat.of CoarseC2)).comp
            (show (TopCat.of CoarseC2).SimplexSpace 0 from
              ContinuousMap.const _ (1 : CoarseC2)))) = g' a := by
      intro a
      by_contra ha
      exact (hempty ▸ (show a ∈ {a | _} from ha) : a ∈ (∅ : Set CoarseC2))
    have h2 := (h1 (Multiplicative.ofAdd (1 : ZMod 2))).trans
      ((hconst (Multiplicative.ofAdd (1 : ZMod 2))).trans (h1 1).symm)
    have h3 : (Multiplicative.ofAdd (1 : ZMod 2) : CoarseC2) * 1 = 1 * 1 :=
      congrArg (fun τ : C(stdSimplex ℝ (Fin 1), TopCat.of CoarseC2) => τ (stdSimplex.vertex 0)) h2
    rw [mul_one, mul_one] at h3
    exact absurd (congrArg Multiplicative.toAdd h3) (by decide)

end GromovNormMeasureSanity
