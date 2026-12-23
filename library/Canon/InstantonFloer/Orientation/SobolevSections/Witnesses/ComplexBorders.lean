/-
Complex borders of the complex linear operator of the trivial connection over the round cylinder.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Cokernel
import Canon.Lemmas.InstantonFloer.SobolevSections.Crossing
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.SobolevSections.Riemannian
import Canon.Lemmas.InstantonFloer.TrivialConnection.ComplexSigns

/-!
# Complex borders over the round cylinder

A border of complex unknowns and complex linear equations for the operator `d/dt + K¹` of the
trivial connection is a complex framing exactly when a complex matrix of integrals is invertible.

## Main results

* `SingularInstanton.SobolevSectionsTests.isComplexStructureOn_domain`: the operator `d/dt + K¹` is
  complex linear on the weighted spaces.
* `SingularInstanton.SobolevSectionsTests.isComplexFraming_complexBorder_iff`: the complex framings.
-/

open scoped Quaternion Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton.SobolevSectionsTests

open TrivialConnection

/-- The norm of the round cylinder is quadratic. -/
private theorem roundData_quadratic_norm : roundData.IsQuadratic roundData.norm := by
  first
  | exact isQuadratic_norm ..
  | exact isQuadratic_cylinderData ..
  | exact isQuadratic_norm_cylinderData ..
  | exact isQuadratic_cylinderData_norm ..
  | exact isQuadratic_roundData ..
  | exact isQuadratic_norm_roundData ..
  | exact roundData_isQuadratic ..
  | exact roundData_isQuadratic_norm ..
  | exact cylinderData_isQuadratic_norm ..
  | exact (isQuadratic_cylinderData ..).1
  | exact (isQuadratic_roundData ..).1
  | constructor
  | unfold SobolevData.IsQuadratic

/-- The norm of the values over the round cylinder is quadratic. -/
private theorem roundData_quadratic_valueNorm : roundData.IsQuadratic roundData.valueNorm := by
  first
  | exact roundData_quadratic_norm
  | exact isQuadratic_valueNorm ..
  | exact isQuadratic_valueNorm_cylinderData ..
  | exact isQuadratic_cylinderData_valueNorm ..
  | exact isQuadratic_valueNorm_roundData ..
  | exact roundData_isQuadratic_valueNorm ..
  | exact cylinderData_isQuadratic_valueNorm ..
  | exact (isQuadratic_cylinderData ..).2
  | exact (isQuadratic_roundData ..).2
  | constructor
  | unfold SobolevData.IsQuadratic

/-- The complex structure on the values of a section. -/
theorem valueAt_fieldStructure (v : PairPath) (q : ℝ × EuclideanSpace ℝ (Fin 4)) :
    valueAt (fieldStructure v) q = complexValue (valueAt v q) := by
  rw [valueAt, fieldStructure, complexStructure_one_firstField]
  rfl

/-- The values of the complex structure on a class. -/
theorem coeFn_mapClass (u : SectionClass) :
    mapClass fieldStructure u =ᵐ[cylinderMeasure] fun q => complexValue (u q) := by
  have h : valueAt (fieldStructure (ofClass u)) = fun q => complexValue (u q) := funext fun q => by
    rw [valueAt_fieldStructure, valueAt_ofClass]
  exact (coeFn_toClass (u := fieldStructure (ofClass u)) (h ▸
    complexValue.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable)).trans
      (.of_eq h)

/-- The complex structure commutes with multiplication by the weight. -/
theorem weighted_mapClass (ε : ℝ) (u : SectionClass) :
    weighted ε (mapClass fieldStructure u) =ᵐ[cylinderMeasure]
      fun q => complexValue (weighted ε u q) :=
  (coeFn_mapClass u).mono fun q hq => by simp only [weighted, hq, map_smul]

/-- The complex structure is linear. -/
theorem mapClass_add_smul (u w : SectionClass) (c : ℝ) : mapClass fieldStructure (u + c • w) =
    mapClass fieldStructure u + c • mapClass fieldStructure w := by
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_mapClass (u + c • w), coeFn_mapClass u, coeFn_mapClass w,
    AEEqFun.coeFn_add u (c • w), AEEqFun.coeFn_smul c w,
    AEEqFun.coeFn_add (mapClass fieldStructure u) (c • mapClass fieldStructure w),
    AEEqFun.coeFn_smul c (mapClass fieldStructure w)] with q h1 h2 h3 h4 h5 h6 h7
  rw [h1, h4, h6, Pi.add_apply, Pi.add_apply, h5, h7, Pi.smul_apply, Pi.smul_apply, h2, h3, map_add,
    map_smul]

/-- Its square is minus the identity. -/
theorem mapClass_mapClass (u : SectionClass) :
    mapClass fieldStructure (mapClass fieldStructure u) = -u := by
  refine AEEqFun.ext ?_
  filter_upwards [coeFn_mapClass (mapClass fieldStructure u), coeFn_mapClass u, AEEqFun.coeFn_neg u]
    with q h1 h2 h3
  rw [h1, h2, h3]
  exact Prod.ext rfl (funext fun a => by fin_cases a <;> rfl)

/-- The set `U` is a real linear space, which `J` maps linearly to itself with square minus the
identity. -/
def IsComplexStructureOn (J : SectionClass → SectionClass) (U : Set SectionClass) : Prop :=
  (∃ V : Submodule ℝ SectionClass, (V : Set SectionClass) = U ∧
    (∀ u w : V, J (u.1 + w.1) = J u.1 + J w.1) ∧ ∀ (c : ℝ) (u : V), J (c • u.1) = c • J u.1) ∧
  ∀ u ∈ U, J u ∈ U ∧ J (J u) = -u

/-- It is a complex structure on the linear spaces that it preserves. -/
theorem isComplexStructureOn_fieldStructure {U : Submodule ℝ SectionClass}
    (hU : ∀ u ∈ U, mapClass fieldStructure u ∈ U) :
    IsComplexStructureOn (mapClass fieldStructure) U := by
  have h0 : mapClass fieldStructure 0 = 0 := by
    have h := mapClass_add_smul 0 0 1
    rw [one_smul ℝ (0 : SectionClass), one_smul ℝ (mapClass fieldStructure 0), add_zero] at h
    exact left_eq_add.1 h
  refine ⟨⟨U, rfl, fun u w => ?_, fun c u => ?_⟩,
    fun u hu => ⟨hU u hu, mapClass_mapClass u⟩⟩
  · have h := mapClass_add_smul u.1 w.1 1
    rwa [one_smul ℝ w.1, one_smul ℝ (mapClass fieldStructure w.1)] at h
  · have h := mapClass_add_smul 0 u.1 c
    rwa [zero_add, h0, zero_add] at h

/-- The operator `d/dt + K¹` is complex linear. -/
theorem isImage_mapClass {ε : ℝ} {u w : SectionClass}
    (h : roundData.IsImage (trivialOperator 1) ε u w) : roundData.IsImage (trivialOperator 1) ε
      (mapClass fieldStructure u) (mapClass fieldStructure w) := by
  obtain ⟨U, hU, -⟩ := mem_values_iff.1 h.1
  obtain ⟨W, hW, -⟩ := mem_values_iff.1 h.2.1
  have e : (fun a => (![1 - 2, -2, -2] : Fin 3 → ℝ) a - ε) = ![-1 - ε, -2 - ε, -2 - ε] :=
    funext fun a => by fin_cases a <;> norm_num
  have hc : ∀ {v : SectionClass} {V : Lp (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) 2 cylinderMeasure},
      V =ᵐ[cylinderMeasure] weighted ε v →
        complexValue.compLp V =ᵐ[cylinderMeasure] weighted ε (mapClass fieldStructure v) :=
    fun {v V} hV => by
      filter_upwards [complexValue.coeFn_compLp V, hV, weighted_mapClass ε v] with q h1 h2 h3
      rw [h1, h2, h3]
  have h1 := (isImage_iff (transitionOperator_testPath 1) hU hW).1 h
  refine (isImage_iff (transitionOperator_testPath 1) (hc hU) (hc hW)).2 ?_
  rw [e] at h1 ⊢
  exact h1.complex

/-- **Complex structures** on the spaces between which the operator `d/dt + K¹` acts. -/
theorem isComplexStructureOn_domain (ε : ℝ) :
    IsComplexStructureOn (mapClass fieldStructure) (roundData.domain (trivialOperator 1) ε) ∧
      IsComplexStructureOn (mapClass fieldStructure) (roundData.values ε) ∧
      ∀ u ∈ roundData.domain (trivialOperator 1) ε,
        roundData.extend (trivialOperator 1) ε (mapClass fieldStructure u) =
          mapClass fieldStructure (roundData.extend (trivialOperator 1) ε u) := by
  have hc : roundData.IsClosable (trivialOperator 1) := by
    first
    | exact isClosable_trivialOperator ..
    | exact isClosable_transitionOperator ..
    | exact isClosable_cylinderData (transitionOperator_testPath 1) ..
    | exact isClosable (transitionOperator_testPath 1) ..
    | constructor
  have he : ∀ {u w : SectionClass}, roundData.IsImage (trivialOperator 1) ε u w →
      roundData.extend (trivialOperator 1) ε u = w := fun h =>
    SobolevData.extend_eq roundData_quadratic_norm roundData_quadratic_valueNorm hc.1 (hc.2 _) h
  refine ⟨isComplexStructureOn_fieldStructure (U := SobolevData.domainSubmodule
      roundData_quadratic_norm roundData_quadratic_valueNorm hc.1 ε) fun u hu => ?_,
    isComplexStructureOn_fieldStructure (U := roundData_quadratic_valueNorm.squareSubmodule ε)
      fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨w, hw⟩ := hu
    exact ⟨_, isImage_mapClass hw⟩
  · obtain ⟨U, hU, h0⟩ := mem_values_iff.1 hu
    refine mem_values_iff.2 ⟨complexValue.compLp U, ?_, ?_⟩
    · filter_upwards [complexValue.coeFn_compLp U, hU, weighted_mapClass ε u] with q h1 h2 h3
      rw [h1, h2, h3]
    · filter_upwards [complexValue.coeFn_compLp U, h0] with q h1 h2
      rw [h1]
      have h3 : (-(U q).2 0).re = 0 := by rw [Quaternion.re_neg, h2.2, neg_zero]
      refine ⟨h3, fun a => ?_⟩
      fin_cases a
      · exact h2.1
      · show (-(U q).2 2).re = 0
        rw [Quaternion.re_neg, h2.2, neg_zero]
      · exact h2.2 1
  · obtain ⟨w, hw⟩ := hu
    rw [he hw, he (isImage_mapClass hw)]

theorem fieldStructure_testPath (p : testSpace × (Fin 3 → testSpace)) :
    fieldStructure (testPath p) = testPath (complexPair testSpace p) := by
  funext t
  rw [fieldStructure, complexStructure_one_firstField]
  refine Prod.ext rfl (funext fun a => ?_)
  fin_cases a <;> rfl

theorem fieldStructure_mem {φ : PairPath} (hφ : φ ∈ roundData.testSections) :
    fieldStructure φ ∈ roundData.testSections := by
  obtain ⟨p, rfl⟩ := exists_testPath_eq hφ
  rw [fieldStructure_testPath, testSections_cylinderData]
  exact testPath_mem _

/-- The operator `d/dt + K¹` is complex linear on smooth sections with compact support. -/
theorem trivialOperator_fieldStructure {φ : PairPath} (hφ : φ ∈ roundData.testSections) :
    trivialOperator 1 (fieldStructure φ) = fieldStructure (trivialOperator 1 φ) := by
  obtain ⟨p, rfl⟩ := exists_testPath_eq hφ
  have e : (![1 - 2, -2, -2] : Fin 3 → ℝ) = ![-1, -2, -2] :=
    funext fun a => by fin_cases a <;> norm_num
  rw [fieldStructure_testPath, trivialOperator, transitionOperator_testPath,
    transitionOperator_testPath, fieldStructure_testPath, e]
  refine congrArg testPath ?_
  rw [cylinderMap, LinearMap.add_apply, LinearMap.add_apply, map_add, frameSymbol_complexPair]
  refine congrArg (· + _) (Prod.ext ?_ (funext fun a => ?_))
  · exact map_neg timeMap _
  · fin_cases a
    · rfl
    · exact map_neg timeMap _
    · rfl

/-- The complex structure is skew for the integral of the inner product. -/
theorem integralAgainst_fieldStructure (η v : PairPath) :
    integralAgainst (fieldStructure η) v = -integralAgainst η (fieldStructure v) := by
  rw [integralAgainst, integralAgainst, ← integral_neg]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [valueAt_fieldStructure]
  simp [complexValue, complexPair, Fin.sum_univ_three]
  ring

/-- The complex structure on the class of a measurable section. -/
theorem mapClass_toClass {φ : PairPath} (hφ : AEStronglyMeasurable (valueAt φ) cylinderMeasure) :
    mapClass fieldStructure (toClass φ) = toClass (fieldStructure φ) := by
  refine toClass_congr ((valueAt_ofClass_toClass hφ).mono fun q hq => ?_)
  rw [valueAt_fieldStructure, valueAt_fieldStructure, hq]

/-- The integral against a section of the complex structure on a class. -/
theorem integralAgainst_mapClass (η : PairPath) (u : SectionClass) :
    integralAgainst η (ofClass (mapClass fieldStructure u)) =
      integralAgainst η (fieldStructure (ofClass u)) := by
  refine integralAgainst_congr η (valueAt_ofClass_toClass ?_)
  have h : valueAt (fieldStructure (ofClass u)) = fun q => complexValue (u q) := funext fun q => by
    rw [valueAt_fieldStructure, valueAt_ofClass]
  rw [h]
  exact complexValue.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable

/-- The complex structure is an isometry for the integral of the inner product. -/
theorem integralAgainst_fieldStructure_fieldStructure (η v : PairPath) :
    integralAgainst (fieldStructure η) (fieldStructure v) = integralAgainst η v := by
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [valueAt_fieldStructure]
  simp [complexValue, complexPair, Fin.sum_univ_three]
  ring

/-- The complex linear function `v ↦ ∫ ⟨η, v⟩ - i ∫ ⟨η, J v⟩` of sections. -/
def complexIntegral (η v : PairPath) : ℂ :=
  ⟨integralAgainst η v, -integralAgainst η (fieldStructure v)⟩

theorem complexIntegral_mapClass (η : PairPath) (u : SectionClass) :
    complexIntegral η (ofClass (mapClass fieldStructure u)) =
      Complex.I * complexIntegral η (ofClass u) := by
  refine Complex.ext ?_ ?_
  · simp [complexIntegral, integralAgainst_mapClass]
  · simp [complexIntegral, ← integralAgainst_fieldStructure, integralAgainst_mapClass,
      integralAgainst_fieldStructure_fieldStructure]

/-- The border of the complex unknowns `D (u j)`, for `D = d/dt + K¹`, of the complex linear
integrals against the sections `η i` and of the complex matrix `M`. -/
def complexBorder {k : ℕ} (u η : Fin k → PairPath) (M : Matrix (Fin k) (Fin k) ℂ) :
    Border PairPath PairPath :=
  .ofComplex fieldStructure k k (fun j => trivialOperator 1 (u j))
    (fun v i => complexIntegral (η i) v) M

/-- The sections `u j` and `J (u j)`, in this order. -/
def paired {k : ℕ} (u : Fin k → PairPath) (j : Fin (k * 2)) : PairPath :=
  if (j.modNat : ℕ) = 0 then u j.divNat else fieldStructure (u j.divNat)

theorem paired_mem {k : ℕ} {u : Fin k → PairPath} (hu : ∀ j, u j ∈ roundData.testSections)
    (j : Fin (k * 2)) : paired u j ∈ roundData.testSections := by
  rw [paired]
  split_ifs
  exacts [hu _, fieldStructure_mem (hu _)]

/-- On functions the operator `d/dt + K⁰` does not commute with the complex structure. -/
theorem cylinderMap_complexPair (f : testSpace) :
    cylinderMap (-0) ![0 - 2, -2, -2] (complexPair testSpace (f, 0)) =
      complexPair testSpace (cylinderMap (-0) ![0 - 2, -2, -2] (f, 0)) +
        (-2 : ℝ) • complexPair testSpace (f, 0) := by
  refine Prod.ext ?_ (funext fun a => ?_)
  · simp [cylinderMap, onPairs, frameSymbol, complexPair, Fin.sum_univ_three]
  · fin_cases a <;> simp [cylinderMap, onPairs, frameSymbol, complexPair, Fin.sum_univ_three]
    exact (neg_smul _ _).symm

/-- The linearised operator of the trivial connection is not complex linear. -/
theorem exists_extend_mapClass_ne (ε : ℝ) : ∃ u ∈ roundData.domain (trivialOperator 0) ε,
    roundData.extend (trivialOperator 0) ε (mapClass fieldStructure u) ≠
      mapClass fieldStructure (roundData.extend (trivialOperator 0) ε u) := by
  have hc : roundData.IsClosable (trivialOperator 0) := by
    first
    | exact isClosable_trivialOperator ..
    | exact isClosable_transitionOperator ..
    | exact isClosable_cylinderData (transitionOperator_testPath 0) ..
    | exact isClosable (transitionOperator_testPath 0) ..
    | constructor
  have hO : roundData.IsOpenPart :=
    ⟨fun t x hx => mem_sphere_zero_iff_norm.1 hx, Set.univ, isOpen_univ, fun t x hx =>
      ⟨fun _ => Set.mem_univ _, fun _ => mem_sphere_zero_iff_norm.2 hx⟩⟩
  obtain ⟨η, hη, hv, -, h0⟩ := SobolevData.exists_orthogonal hO (t₀ := 0) (x₀ := 1)
    (mem_sphere_zero_iff_norm.2 norm_one) (ψ := Fin.elim0) fun j => j.elim0
  obtain ⟨⟨f, b⟩, rfl⟩ := exists_testPath_eq hη
  obtain rfl : b = 0 := funext fun a => testSpace_ext fun t x _ =>
    (congrArg ((b a).1 t) (Quaternion.linearIsometryEquivTuple.symm_apply_apply x)).symm.trans
      (hv (t, Quaternion.linearIsometryEquivTuple x) a)
  have hJ := fieldStructure_mem hη
  have hD := trivialOperator_mem_testSections 0 hη
  have he : ∀ {φ : PairPath}, φ ∈ roundData.testSections →
      toClass φ ∈ roundData.domain (trivialOperator 0) ε ∧
        roundData.extend (trivialOperator 0) ε (toClass φ) = toClass (trivialOperator 0 φ) :=
    fun hφ => SobolevData.extend_toClass roundData_quadratic_norm roundData_quadratic_valueNorm hc
      (fun _ h => trivialOperator_mem_testSections 0 h) ε hφ
  have h1 := he hη
  refine ⟨toClass (testPath (f, 0)), h1.1, fun h => h0 ?_⟩
  rw [mapClass_toClass (SobolevData.aestronglyMeasurable_of_test hη),
    (he hJ).2, h1.2,
    mapClass_toClass (SobolevData.aestronglyMeasurable_of_test hD)] at h
  have h2 : trivialOperator 0 (fieldStructure (testPath (f, 0))) =
      fieldStructure (trivialOperator 0 (testPath (f, 0))) +
        (-2 : ℝ) • fieldStructure (testPath (f, 0)) := by
    rw [trivialOperator, transitionOperator_testPath, fieldStructure_testPath,
      transitionOperator_testPath, fieldStructure_testPath, cylinderMap_complexPair]
    rfl
  have hi : ∀ {φ : PairPath}, φ ∈ roundData.testSections →
      integralAgainst (fieldStructure (testPath (f, 0))) (ofClass (toClass φ)) =
        integralAgainst (fieldStructure (testPath (f, 0))) φ := fun hφ =>
    integralAgainst_congr _ (valueAt_ofClass_toClass (SobolevData.aestronglyMeasurable_of_test hφ))
  have h3 := congrArg (fun u => integralAgainst (fieldStructure (testPath (f, 0))) (ofClass u)) h
  simp only [hi (trivialOperator_mem_testSections 0 hJ), hi (fieldStructure_mem hD)] at h3
  rw [h2] at h3
  first
  | rw [SobolevData.integralAgainst_test hJ (fieldStructure_mem hD) hJ] at h3
  | rw [SobolevData.integralAgainst_test roundData_quadratic_norm hJ (fieldStructure_mem hD) hJ]
      at h3
  | rw [SobolevData.integralAgainst_test roundData_quadratic_valueNorm hJ (fieldStructure_mem hD)
      hJ] at h3
  | rw [SobolevData.integralAgainst_test hO hJ (fieldStructure_mem hD) hJ] at h3
  rw [integralAgainst_fieldStructure_fieldStructure (testPath (f, 0)) (testPath (f, 0))] at h3
  linarith

variable {k : ℕ} {u η : Fin k → PairPath} (hu : ∀ j, u j ∈ roundData.testSections)
  (hη : ∀ i, η i ∈ roundData.testSections) (M : Matrix (Fin k) (Fin k) ℂ)
include hu

/-- As a real border it has twice as many unknowns and equations. -/
theorem complexBorder_eq : complexBorder u η M =
    squareBorder (trivialOperator 1) (paired u) (paired η) (complexBorder u η M).M := by
  refine congrArg₂ (fun ψ Q => (⟨k * 2, k * 2, ψ, Q, _⟩ : Border PairPath PairPath))
    (funext fun j => ?_) (funext fun v => funext fun i => ?_)
  · rw [paired]
    split_ifs
    exacts [rfl, (trivialOperator_fieldStructure (hu _)).symm]
  · rw [paired]
    split_ifs
    exacts [rfl, (integralAgainst_fieldStructure _ _).symm]

omit hu in
theorem det_pairingMatrix : (pairingMatrix (paired u) (paired η) (complexBorder u η M).M).det =
    Complex.normSq (M - Matrix.of fun i j => complexIntegral (η i) (u j)).det := by
  rw [← det_realification]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [pairingMatrix, complexBorder, Border.ofComplex, Border.M, paired, Matrix.sub_apply,
    Matrix.of_apply, complexIntegral]
  generalize i.modNat = a
  generalize j.modNat = b
  fin_cases a <;> fin_cases b
  · simp
  · simp [neg_add_eq_sub]
  · simp [integralAgainst_fieldStructure]
  · simp [integralAgainst_fieldStructure_fieldStructure]

include hη

/-- **Complex framings.**  The border of complex unknowns and equations is a complex framing of the
complex linear operator `d/dt + K¹` exactly when the complex matrix of its integrals is invertible.
-/
theorem isComplexFraming_complexBorder_iff : roundData.IsComplexFraming (trivialOperator 1)
    fieldStructure fieldStructure (complexBorder u η M) ↔
      (M - Matrix.of fun i j => complexIntegral (η i) (u j)).det ≠ 0 := by
  have h := isFraming_trivialOperator_iff ⟨zero_le_one, le_rfl⟩ (paired_mem hu) (paired_mem hη)
    (complexBorder u η M).M
  rw [det_pairingMatrix, Ne, Complex.normSq_eq_zero, ← complexBorder_eq hu] at h
  refine Iff.trans ⟨fun hb => ⟨hb.1, hb.2.mono fun ε h1 => ?_⟩, fun hb =>
    ⟨hb.1, hb.2.mono fun ε h1 => ?_⟩⟩ h
  · obtain ⟨-, -, -, -, -, -, -, h2⟩ := h1
    exact h2
  · refine ⟨k, k, fun j => toClass (trivialOperator 1 (u j)),
      fun v i => complexIntegral (η i) (ofClass v), M, ?_,
      fun v _ i => complexIntegral_mapClass (η i) v, h1⟩
    refine congrArg (fun ψ => (⟨k * 2, k * 2, ψ, _, _⟩ : Border SectionClass SectionClass))
      (funext fun j => ?_)
    rw [mapClass_toClass (SobolevData.aestronglyMeasurable_of_test
      (trivialOperator_mem_testSections 1 (hu _))), ← apply_ite toClass]
    rfl

end SingularInstanton.SobolevSectionsTests
