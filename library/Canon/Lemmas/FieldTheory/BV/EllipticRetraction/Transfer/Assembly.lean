/-
Local parametrices of elliptic complexes on fields.
-/
import Canon.Lemmas.Analysis.EllipticTorus.LocalHomotopyApply
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartComplex
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Transfer.FieldMapOfCoefficient

/-!
# Local parametrices of elliptic complexes

In coordinates into the cube the homotopy of the complex of symbols gives a map of fields.  The
remainder of the identity is, after a cut-off inside the inner set or between cut-offs with
disjoint supports, the map of a smoothing operator on coefficient families.  So every point of an
elliptic complex of fields has a local parametrix inside any neighbourhood.

## Main results

* `BVTheory.IsEllipticComplex.exists_isLocalParametrix`: the local parametrix.
-/

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter EllipticTorus

noncomputable section

universe u

namespace BVTheory

/-- The real part commutes with a real matrix. -/
theorem reVec_complexMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℂ (Fin N)) : reVec (complexMatrix P v) = P *ᵥ reVec v := by
  conv_lhs => rw [← complexVec_reVec_add v, complexMatrix_add_I_smul, reVec_add_I_smul]

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- Smoothing only depends on the values on smooth maps. -/
theorem IsSmoothingMap.congr [MeasurableSpace M] {μ : Measure M} {R T : FieldOp E}
    (h : IsSmoothingMap μ T)
    (he : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → R u = T u) : IsSmoothingMap μ R :=
  let ⟨K, h1, h2, h3, h4⟩ := h
  ⟨K, h1, h2, h3, fun u hu x a => by rw [he u hu]; exact h4 u hu x a⟩

/-- The projection commutes with the multiplication by a function. -/
theorem projectField_smul (θ : M → ℝ) (u : M → Fin E.size → ℝ) :
    E.projectField (θ • u) = θ • E.projectField u :=
  funext fun x => Matrix.mulVec_smul (E.proj x) (θ x) (u x)

/-- The projection commutes with differences. -/
theorem projectField_sub (u v : M → Fin E.size → ℝ) :
    E.projectField (u - v) = E.projectField u - E.projectField v :=
  funext fun _ => Matrix.mulVec_sub _ _ _

/-- The projection at a point kills a component when the argument has none of its degree. -/
theorem projectField_apply_eq_zero {u : M → Fin E.size → ℝ} {p : ℤ} (x : M)
    (hu : ∀ c, E.degree c = p → u x c = 0) {a : Fin E.size} (ha : E.degree a = p) :
    E.projectField u x a = 0 := by
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases eq_or_ne (E.degree b) p with hb | hb
  · rw [hu b hb, mul_zero]
  · rw [E.proj_eq_zero x a b (by rw [ha]; exact hb.symm), zero_mul]

namespace CubeChart

variable (e : CubeChart n M)

/-- The value of a map of fields whose operator gives the coefficients of a test function on
which the outer weight is one. -/
theorem fieldMap_eq_of_coeff {a b : (Fin n → ℝ) → ℝ}
    {G : ((Fin n → ℤ) → EuclideanSpace ℂ (Fin E.size)) →
      (Fin n → ℤ) → EuclideanSpace ℂ (Fin E.size)}
    {k : (Fin n → ℝ) → EuclideanSpace ℂ (Fin E.size)} (hk : ContDiff ℝ ∞ k)
    (hks : tsupport k ⊆ openCube (Fin n)) (hka : ∀ z ∈ tsupport k, a z = 1)
    {u v : M → Fin E.size → ℝ}
    (hG : G (EllipticTorus.coeff (e.reading b (E.projectField u))) = EllipticTorus.coeff k)
    (hPv : E.projectField v = v) (hv0 : ∀ x ∉ e.source, v x = 0)
    (hvk : ∀ z ∈ e.target, v (e.param z) = reVec (k z)) : e.fieldMap E a b G u = v := by
  suffices h : e.coordinateMap a b G (E.projectField u) = v by rw [fieldMap, h, hPv]
  funext x
  by_cases hx : x ∈ e.source
  · have hz := e.coord_mem x hx
    have hper := isPeriodic_periodize k
    have hd := contDiff_periodize hks hk
    have hval : fourierSeries (EllipticTorus.coeff k) (e.coord x) = k (e.coord x) := by
      rw [← coeff_periodize hks, ← eq_fourierSeries hper hd.continuous
        (kerNorm_coeff_ne_top 0 hper hd), periodize_of_mem_openCube k (e.target_subset hz)]
    rw [coordinateMap, indicator_of_mem hx, hG, hval]
    conv_rhs => rw [← e.param_coord x hx, hvk _ hz]
    by_cases hs : e.coord x ∈ tsupport k
    · rw [hka _ hs, one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  · rw [coordinateMap, indicator_of_notMem hx, hv0 x hx]

/-- A reading with a weight is the product with that weight of a reading with a weight that is
one on its support. -/
theorem coeff_reading_eq_cutMul {σ χ : (Fin n → ℝ) → ℝ} (hσ : IsTest σ) (hχ : IsTest χ)
    (h : ∀ z ∈ tsupport σ, χ z = 1) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    EllipticTorus.coeff (e.reading σ u) =
      cutMul σ (EllipticTorus.coeff (e.reading χ u)) := by
  rw [cutMul, ← coeff_cut_smul hσ.2 hσ.1
    (integrableOn_unitCube (e.contDiff_reading hχ hu).continuous)]
  refine congrArg EllipticTorus.coeff (funext fun z => ?_)
  by_cases hz : z ∈ tsupport σ
  · simp [reading, h z hz, Complex.coe_smul]
  · simp [reading, image_eq_zero_of_notMem_tsupport hz]

/-- The product of a test function and a function on the manifold read in coordinates. -/
theorem isTest_mul_param {χ : (Fin n → ℝ) → ℝ} (hχ : IsTest χ) {θ : M → ℝ}
    (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ) :
    IsTest (fun z => χ z * θ (e.param z)) ∧
      tsupport (fun z => χ z * θ (e.param z)) ⊆ tsupport χ ∩ e.param ⁻¹' tsupport θ :=
  ⟨⟨hχ.1.mul (contMDiff_iff_contDiff.1 (hθ.comp e.contMDiff_param)),
      tsupport_mul_subset_left.trans hχ.2⟩,
    subset_inter tsupport_mul_subset_left (tsupport_mul_subset_right.trans
      (tsupport_comp_subset_preimage θ e.contMDiff_param.continuous))⟩

section

variable {C : SymbolComplex (Fin n) (EuclideanSpace ℂ (Fin E.size))} {z₀ : Fin n → ℝ}
  (L : SymbolComplex.LocalHomotopy C z₀) {Q : FieldOp E}

/-- The outer set lies in the target. -/
theorem outer_subset_target (hdom : C.domain = e.target) : L.outer ⊆ e.target := fun _ hz =>
  hdom ▸ (L.outer_subset hz).1

/-- The support of the cut-off lies in the target. -/
theorem tsupport_cutoff_subset_target (hdom : C.domain = e.target) :
    tsupport L.cutoff ⊆ e.target :=
  L.tsupport_cutoff.trans (e.outer_subset_target L hdom)

variable (hdom : C.domain = e.target)
  (hbun : ∀ z, C.bundle z = complexMatrix (E.proj (e.param z)))

include hbun in
/-- The homotopy on a field is the real part of that on a test function equal to the field near
the cut-off. -/
theorem fieldMap_homotopy_param {w : M → Fin E.size → ℝ} (hPw : E.projectField w = w)
    {f : (Fin n → ℝ) → EuclideanSpace ℂ (Fin E.size)} (hf : ContDiff ℝ ∞ f)
    (hfw : ∀ z ∈ tsupport L.cutoff, f z = complexVec (w (e.param z)))
    {z : Fin n → ℝ} (hz : z ∈ e.target) :
    e.fieldMap E L.cutoff L.cutoff L.homotopy w (e.param z) = reVec (L.apply f z) := by
  have hr : e.reading L.cutoff w = fun y => (L.cutoff y : ℂ) • f y := funext fun y => by
    by_cases hy : y ∈ tsupport L.cutoff
    · simp [reading, hfw y hy, Complex.coe_smul]
    · simp [reading, image_eq_zero_of_notMem_tsupport hy]
  have hval : reVec (L.apply f z) = e.coordinateMap L.cutoff L.cutoff L.homotopy w (e.param z) := by
    rw [coordinateMap, indicator_of_mem (e.param_mem z hz), hr, e.coord_param z hz,
      ← map_smul, SymbolComplex.LocalHomotopy.apply, Complex.coe_smul]
  rw [fieldMap, hPw, FieldBundle.projectField, ← hval, ← reVec_complexMatrix, ← hbun]
  by_cases hzO : z ∈ L.outer
  · rw [L.bundle_apply hf z hzO]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hzO (L.tsupport_apply hf h), map_zero]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

include hdom in
omit [IsManifold (𝓡 n) ∞ M] in
/-- The homotopy is a proper map of fields. -/
theorem isProperFieldMap_homotopy : IsProperFieldMap (e.fieldMap E L.cutoff L.cutoff L.homotopy) :=
  e.isProperFieldMap_fieldMap L.isOfOrder_homotopy L.isTest_cutoff
    (e.tsupport_cutoff_subset_target L hdom) L.isTest_cutoff

/-- Off the carrier of the cut-off the homotopy and what follows it vanish. -/
theorem differential_homotopy_eq_zero (hQ : IsFieldOperator 1 Q)
    (hH : IsProperFieldMap (e.fieldMap E L.cutoff L.cutoff L.homotopy))
    {w : M → Fin E.size → ℝ} (hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w) {x : M}
    (hx : x ∉ e.carrier L.cutoff) :
    Q (e.fieldMap E L.cutoff L.cutoff L.homotopy w) x = 0 ∧
      e.fieldMap E L.cutoff L.cutoff L.homotopy (Q w) x = 0 := by
  obtain ⟨r, hr⟩ := hQ.isDiffOp
  refine ⟨?_, e.fieldMap_eq_zero _ hx⟩
  rw [hr.apply_congr_nhds (hH.contMDiff_apply hw) (v := 0) contMDiff_const
    (eventually_of_mem ((e.isCompact_carrier L.isTest_cutoff).isClosed.isOpen_compl.mem_nhds hx)
      fun y hy => e.fieldMap_eq_zero _ hy), hr.map_zero, Pi.zero_apply]

variable (hdiff : ∀ F, ContDiffOn ℝ ∞ F e.target → ∀ u w : M → Fin E.size → ℝ,
  ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w →
  ∀ z ∈ e.target,
    (F =ᶠ[𝓝 z] fun y => complexVec (u (e.param y)) + Complex.I • complexVec (w (e.param y))) →
    C.diff F z = complexVec (Q u (e.param z)) + Complex.I • complexVec (Q w (e.param z)))

include hdom hbun hdiff in
/-- The commutator of the differential and the homotopy on a field, in coordinates. -/
theorem exists_commutator_param (hQ : IsFieldOperator 1 Q) {w : M → Fin E.size → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w) (hPw : E.projectField w = w)
    {f : (Fin n → ℝ) → EuclideanSpace ℂ (Fin E.size)} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ L.outer)
    (hfw : ∀ z ∈ tsupport L.cutoff, f =ᶠ[𝓝 z] fun y => complexVec (w (e.param y))) :
    ∃ k, ContDiff ℝ ∞ k ∧ tsupport k ⊆ tsupport L.cutoff ∧
      EllipticTorus.coeff k = L.diffOp (L.homotopy (EllipticTorus.coeff f)) +
        L.homotopy (L.diffOp (EllipticTorus.coeff f)) ∧
      ∀ z ∈ e.target, reVec (k z) = Q (e.fieldMap E L.cutoff L.cutoff L.homotopy w) (e.param z) +
        e.fieldMap E L.cutoff L.cutoff L.homotopy (Q w) (e.param z) := by
  obtain ⟨r, hr⟩ := hQ.isDiffOp
  obtain ⟨m, σ, hsym⟩ := C.exists_hasSymbol_diff
  have hOT := e.outer_subset_target L hdom
  have hOX : L.outer ⊆ C.domain := fun x hx => (L.outer_subset hx).1
  have hH := e.isProperFieldMap_homotopy L hdom
  obtain ⟨g1, g2, g3⟩ := L.apply_spec hf
  obtain ⟨hDg, hDgs⟩ := hsym.contDiff_indicator C.isOpen_domain L.isOpen_outer hOX g1
    (L.tsupport_apply hf)
  obtain ⟨hDf, hDfs⟩ := hsym.contDiff_indicator C.isOpen_domain L.isOpen_outer hOX hf hfs
  obtain ⟨g1', g2', g3'⟩ := L.apply_spec hDf
  refine ⟨L.outer.indicator (C.diff (L.apply f)) + L.apply (L.outer.indicator (C.diff f)),
    hDg.add g1', (tsupport_add _ _).trans (union_subset (hDgs.trans g2) g2'), ?_,
    fun z hz => ?_⟩
  · rw [coeff_add (integrableOn_unitCube hDg.continuous) (integrableOn_unitCube g1'.continuous),
      g3', ← L.represents_diffOp f hf hfs, ← L.represents_diffOp _ g1 (L.tsupport_apply hf), g3]
  have hQw := hr.contMDiff_apply w hw
  rw [Pi.add_apply, map_add, e.fieldMap_homotopy_param L hbun
    (hQ.projectField_apply w hw) hDf ?_ hz]
  · congr 1
    by_cases hzO : z ∈ L.outer
    · have hw' := e.contMDiff_lift (imVec.contDiff.comp g1)
      rw [indicator_of_mem hzO, hdiff _ g1.contDiffOn _ _ (hH.contMDiff_apply hw) hw' z hz,
        reVec_add_I_smul]
      filter_upwards [e.isOpen_target.eventually_mem hz] with y hy
      rw [e.fieldMap_homotopy_param L hbun hPw hf (fun t ht => (hfw t ht).eq_of_nhds) hy,
        e.lift_param _ hy]
      exact (complexVec_reVec_add _).symm
    · rw [indicator_of_notMem hzO, map_zero]
      refine (e.differential_homotopy_eq_zero L hQ hH hw ?_).1.symm
      rintro ⟨z', hz', heq⟩
      have h := congrArg e.coord heq
      rw [e.coord_param z' (e.tsupport_cutoff_subset_target L hdom hz'), e.coord_param z hz] at h
      exact hzO (h ▸ L.tsupport_cutoff hz')
  · intro y hy
    have hyO := L.tsupport_cutoff hy
    rw [indicator_of_mem hyO, hdiff f hf.contDiffOn w 0 hw contMDiff_const y (hOT hyO)
      ((hfw y hy).mono fun t ht => by simp [ht]), hr.map_zero]
    simp

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

include hdom hbun hdiff in
/-- The remainder is smoothing between cut-offs with disjoint supports. -/
theorem isSmoothingMap_remainder_of_disjoint (hμ : IsSmoothPositiveDensity n μ)
    (hQ : IsFieldOperator 1 Q) {θ₁ θ₂ : M → ℝ} (hθ₁ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ₁)
    (hθ₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ₂) (hd : Disjoint (tsupport θ₁) (tsupport θ₂)) :
    IsSmoothingMap μ
      (mulField E θ₁ ∘ homotopyRemainder Q (e.fieldMap E L.cutoff L.cutoff L.homotopy) ∘
        mulField E θ₂ : FieldOp E) := by
  have hcube : L.outer ⊆ openCube (Fin n) := fun x hx => (L.outer_subset hx).2
  have hOT := e.outer_subset_target L hdom
  have hH := e.isProperFieldMap_homotopy L hdom
  obtain ⟨χ, hχ, hχO, hχ1⟩ := exists_isTest_between (isClosed_tsupport L.cutoff) L.isOpen_outer
    L.tsupport_cutoff hcube
  obtain ⟨β, hβ, hβO, hβ1⟩ := exists_isTest_between (isClosed_tsupport χ) L.isOpen_outer hχO hcube
  obtain ⟨hσ₁, hσ₁s⟩ := e.isTest_mul_param hχ hθ₁
  obtain ⟨hσ₂, hσ₂s⟩ := e.isTest_mul_param hχ hθ₂
  set σ₁ := fun z => χ z * θ₁ (e.param z)
  set σ₂ := fun z => χ z * θ₂ (e.param z)
  have hτ₁ := L.isOfOrder_diffOp
  have hτ₂ := L.isOfOrder_homotopy
  have hA := hτ₁.comp hτ₂
  have hB : IsOfOrder (L.homotopyOrder + L.diffOrder) fun c => L.homotopy (L.diffOp c) :=
    (hτ₂.comp hτ₁).mono (le_of_eq (add_comm _ _))
  have hsm : IsSmoothing fun c =>
      -cutMul σ₁ (L.diffOp (L.homotopy (cutMul σ₂ c)) + L.homotopy (L.diffOp (cutMul σ₂ c))) :=
    (((L.isPseudoLocalInCube_diffOp.comp hτ₁ L.isPseudoLocalInCube_homotopy hτ₂).add hA
      (L.isPseudoLocalInCube_homotopy.comp hτ₂ L.isPseudoLocalInCube_diffOp hτ₁)
        hB).isSmoothing_of_disjoint (hA.add hB) hσ₁ hσ₂
        (hd.preimage e.param |>.mono (hσ₁s.trans inter_subset_right)
          (hσ₂s.trans inter_subset_right))).neg
  refine (e.isSmoothingMap_fieldMap (a := χ) (b := β) hμ hsm hχ (hχO.trans hOT) hβ
    (hβO.trans hOT)).congr fun u hu => ?_
  have hPu := contMDiff_projectField (E := E) hu
  set w := θ₂ • E.projectField u with hwdef
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w := hθ₂.smul hPu
  have hPw : E.projectField w = w := by rw [hwdef, projectField_smul, projectField_idem]
  obtain ⟨k, hk, hks, hkc, hkv⟩ := e.exists_commutator_param L hdom hbun hdiff hQ hw hPw
    (f := e.reading σ₂ (E.projectField u)) (e.contDiff_reading hσ₂ hPu)
    (((e.tsupport_reading_subset _).trans (hσ₂s.trans inter_subset_left)).trans hχO)
    fun z hz => (hχ1 z hz).mono fun y hy => by
      simp [reading, σ₂, hy, hwdef]
  have hk' := hσ₁.contDiff_smul hk
  have hk's : tsupport (fun z => -((σ₁ z : ℂ) • k z)) ⊆ tsupport L.cutoff := by
    exact (tsupport_comp_subset neg_zero fun z => (σ₁ z : ℂ) • k z).trans
      ((tsupport_smul_subset_right _ k).trans hks)
  have hrem : ∀ x,
      (mulField E θ₁ ∘ homotopyRemainder Q (e.fieldMap E L.cutoff L.cutoff L.homotopy) ∘
        mulField E θ₂) u x =
      -(θ₁ x • (Q (e.fieldMap E L.cutoff L.cutoff L.homotopy w) x +
        e.fieldMap E L.cutoff L.cutoff L.homotopy (Q w) x)) := fun x => by
    have hdw : θ₁ x • w x = 0 := by
      by_cases h : x ∈ tsupport θ₁
      · simp [hwdef, image_eq_zero_of_notMem_tsupport fun h' => hd.le_bot ⟨h, h'⟩]
      · simp [image_eq_zero_of_notMem_tsupport h]
    simp only [Function.comp_apply, mulField_apply]
    rw [show mulField E θ₂ u = w from rfl, homotopyRemainder, hPw, projectField_sub,
      projectField_sub, hPw, hQ.projectField_apply _ (hH.contMDiff_apply hw),
      hH.projectField_apply _ (hQ.isDiffOp.choose_spec.contMDiff_apply w hw)]
    simp only [Pi.sub_apply, smul_sub, hdw, smul_add]
    abel
  refine (e.fieldMap_eq_of_coeff hk'.1.neg (hk's.trans L.isTest_cutoff.2)
    (fun z hz => (hχ1 z (hk's hz)).eq_of_nhds) ?_ ?_ (fun x hx => ?_) fun z hz => ?_).symm
  · rw [← e.coeff_reading_eq_cutMul hσ₂ hβ
      (fun z hz => (hβ1 z (hσ₂s hz).1).eq_of_nhds) hPu, ← hkc,
      cutMul, ← coeff_cut_smul hσ₁.2 hσ₁.1 (integrableOn_unitCube hk.continuous)]
    rw [← neg_one_smul ℂ (EllipticTorus.coeff _), ← coeff_const_smul]
    exact congrArg EllipticTorus.coeff (funext fun z => by simp)
  · simp only [Function.comp_apply, mulField, projectField_smul, projectField_idem]
  · have hx' : x ∉ e.carrier L.cutoff := fun h =>
      hx (e.carrier_subset (e.tsupport_cutoff_subset_target L hdom) h)
    obtain ⟨h1, h2⟩ := e.differential_homotopy_eq_zero L hQ hH hw hx'
    rw [hrem, h1, h2]
    simp
  · rw [hrem, ← hkv z hz, map_neg, Complex.coe_smul, map_smul]
    by_cases hzk : z ∈ tsupport L.cutoff
    · simp [σ₁, (hχ1 z hzk).eq_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hzk (hks h)]

include hdom hbun hdiff in
/-- The remainder is smoothing on arguments supported in the inner set. -/
theorem isSmoothingMap_remainder_mulField (hμ : IsSmoothPositiveDensity n μ)
    (hQ : IsFieldOperator 1 Q) {θ : M → ℝ} (hθ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) (hθW : tsupport θ ⊆ e.source ∩ e.coord ⁻¹' L.inner) :
    IsSmoothingMap μ (homotopyRemainder Q (e.fieldMap E L.cutoff L.cutoff L.homotopy) ∘
      mulField E θ : FieldOp E) := by
  have hcube : L.outer ⊆ openCube (Fin n) := fun x hx => (L.outer_subset hx).2
  have hOT := e.outer_subset_target L hdom
  have hH := e.isProperFieldMap_homotopy L hdom
  have hIη : L.inner ⊆ tsupport L.cutoff := fun x hx =>
    subset_closure (by simp [(L.cutoff_eq_one x (subset_closure hx)).eq_of_nhds])
  obtain ⟨χ, hχ, hχO, hχ1⟩ := exists_isTest_between (isClosed_tsupport L.cutoff) L.isOpen_outer
    L.tsupport_cutoff hcube
  set K := e.coord '' tsupport θ
  have hK : IsCompact K := hθc.isCompact.image_of_continuousOn
    (e.contMDiffOn_coord.continuousOn.mono fun x hx => (hθW hx).1)
  obtain ⟨φ, hφ, hφO, hφ1⟩ := exists_isTest_between hK.isClosed L.isOpen_inner
    (image_subset_iff.2 fun x hx => (hθW hx).2) fun x hx => hcube (L.inner_subset_outer hx)
  obtain ⟨hσ, hσs⟩ := e.isTest_mul_param hφ hθ
  set σ := fun z => φ z * θ (e.param z)
  have hσθ : ∀ z ∈ e.target, σ z = θ (e.param z) := fun z hz => by
    by_cases h : e.param z ∈ tsupport θ
    · simp [σ, (hφ1 z ⟨_, h, e.coord_param z hz⟩).eq_of_nhds]
    · simp [σ, image_eq_zero_of_notMem_tsupport h]
  have hφT : tsupport φ ⊆ e.target := fun z hz => hOT (L.inner_subset_outer (hφO hz))
  have hφσ : ∀ z, φ z * σ z = σ z := fun z => by
    by_cases hz : z ∈ e.target
    · by_cases h : e.param z ∈ tsupport θ
      · simp [σ, (hφ1 z ⟨_, h, e.coord_param z hz⟩).eq_of_nhds]
      · simp [σ, image_eq_zero_of_notMem_tsupport h]
    · simp [σ, image_eq_zero_of_notMem_tsupport fun h => hz (hφT h)]
  have hση : tsupport σ ⊆ tsupport L.cutoff :=
    (hσs.trans inter_subset_left).trans (hφO.trans hIη)
  have hsm := (L.isSmoothing_sub φ hφ hφO).of_comp_right
    (hσ.isOfOrder_cutMul (V := EuclideanSpace ℂ (Fin E.size)))
  refine (e.isSmoothingMap_fieldMap (a := χ) (b := χ) hμ hsm hχ (hχO.trans hOT) hχ
    (hχO.trans hOT)).congr fun u hu => ?_
  have hPu := contMDiff_projectField (E := E) hu
  set w := θ • E.projectField u with hwdef
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w := hθ.smul hPu
  have hPw : E.projectField w = w := by rw [hwdef, projectField_smul, projectField_idem]
  set f := e.reading σ (E.projectField u)
  have hf : ContDiff ℝ ∞ f := e.contDiff_reading hσ hPu
  have hfs : tsupport f ⊆ L.outer :=
    ((e.tsupport_reading_subset _).trans hση).trans L.tsupport_cutoff
  obtain ⟨k, hk, hks, hkc, hkv⟩ := e.exists_commutator_param L hdom hbun hdiff hQ hw hPw hf hfs
    fun z hz => (e.isOpen_target.eventually_mem
      (e.tsupport_cutoff_subset_target L hdom hz)).mono fun y hy => by
      simp [f, reading, hσθ y hy, hwdef]
  have hb : L.bundleOp (cutMul φ (EllipticTorus.coeff f)) = EllipticTorus.coeff f := by
    rw [cutMul, ← coeff_cut_smul hφ.2 hφ.1 (integrableOn_unitCube hf.continuous),
      show (fun x => (φ x : ℂ) • f x) = f from funext fun x => by
        simp only [f, reading, Complex.coe_smul, smul_smul, hφσ x],
      L.represents_bundleOp f hf hfs]
    refine congrArg EllipticTorus.coeff (funext fun x => ?_)
    by_cases hx : x ∈ L.outer
    · rw [indicator_of_mem hx]
      dsimp only
      rw [hbun]
      simp only [f, reading, ContinuousLinearMap.map_smul_of_tower, complexMatrix_complexVec]
      simp [FieldBundle.projectField, Matrix.mulVec_mulVec, E.proj_mul_proj]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hfs h)]
  have hrem : (homotopyRemainder Q (e.fieldMap E L.cutoff L.cutoff L.homotopy) ∘ mulField E θ) u =
      w - Q (e.fieldMap E L.cutoff L.cutoff L.homotopy w) -
        e.fieldMap E L.cutoff L.cutoff L.homotopy (Q w) := by
    rw [Function.comp_apply, show mulField E θ u = w from rfl, homotopyRemainder, hPw]
  refine (e.fieldMap_eq_of_coeff (hf.sub hk) ?_
    (fun z hz => (hχ1 z ?_).eq_of_nhds) ?_ ?_ (fun x hx => ?_) fun z hz => ?_).symm
  · refine ((tsupport_sub _ _).trans (union_subset (e.tsupport_reading_subset _ |>.trans hση)
      hks)).trans L.isTest_cutoff.2
  · exact (tsupport_sub _ _).trans (union_subset (e.tsupport_reading_subset _ |>.trans hση) hks) hz
  · rw [← e.coeff_reading_eq_cutMul hσ hχ (fun z hz => (hχ1 z (hση hz)).eq_of_nhds) hPu, hb,
      sub_sub, ← hkc, ← coeff_sub (integrableOn_unitCube hf.continuous)
        (integrableOn_unitCube hk.continuous)]
    rfl
  · rw [hrem, projectField_sub, projectField_sub, hPw,
      hQ.projectField_apply _ (hH.contMDiff_apply hw),
      hH.projectField_apply _ (hQ.isDiffOp.choose_spec.contMDiff_apply w hw)]
  · have hx' : x ∉ e.carrier L.cutoff := fun h =>
      hx (e.carrier_subset (e.tsupport_cutoff_subset_target L hdom) h)
    obtain ⟨h1, h2⟩ := e.differential_homotopy_eq_zero L hQ hH hw hx'
    rw [hrem, Pi.sub_apply, Pi.sub_apply, h1, h2]
    simp [hwdef, image_eq_zero_of_notMem_tsupport fun h => hx (hθW h).1]
  · rw [hrem, Pi.sub_apply, Pi.sub_apply, map_sub, hkv z hz, sub_sub]
    congr 1
    simp [f, reading, hσθ z hz, hwdef]
    ext a
    simp

include hdom hbun in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The homotopy lowers the degree by one. -/
theorem isHomogeneousFieldMap_homotopy
    (hproj : ∀ p, C.proj p = complexMatrix (degreeMatrix E p)) :
    IsHomogeneousFieldMap (-1) (e.fieldMap E L.cutoff L.cutoff L.homotopy) := by
  intro u hu a x h
  by_cases hx : x ∈ e.carrier L.cutoff
  swap
  · rw [e.fieldMap_eq_zero _ hx, Pi.zero_apply]
  obtain ⟨z, hz, rfl⟩ := hx
  have hzT := e.tsupport_cutoff_subset_target L hdom hz
  obtain ⟨χ, hχ, -, hχ1⟩ := exists_isTest_between (isClosed_tsupport L.cutoff) L.isOpen_outer
    L.tsupport_cutoff fun x hx => (L.outer_subset hx).2
  have hPu := contMDiff_projectField (E := E) hu
  set f := e.reading χ (E.projectField u)
  have hf : ContDiff ℝ ∞ f := e.contDiff_reading hχ hPu
  have hzero : (fun y => C.proj (E.degree a + 1) (f y)) = fun _ => 0 := funext fun y => by
    simp only [f, reading, hproj, ContinuousLinearMap.map_smul_of_tower, complexMatrix_complexVec]
    rw [show degreeMatrix E (E.degree a + 1) *ᵥ E.projectField u (e.param y) = 0 from ?_]
    · simp
    funext c
    rw [degreeMatrix_mulVec]
    split_ifs with hc
    · exact projectField_apply_eq_zero _ (fun b hb => h _ b (by omega)) hc
    · rfl
  have h0 : L.apply (fun _ => (0 : EuclideanSpace ℂ (Fin E.size))) z = 0 := by
    simp only [SymbolComplex.LocalHomotopy.apply, smul_zero]
    rw [show EllipticTorus.coeff (fun _ : Fin n → ℝ => (0 : EuclideanSpace ℂ (Fin E.size))) = 0
      from coeff_zero, L.isOfOrder_homotopy.map_zero]
    simp [fourierSeries]
  have hval : (e.fieldMap E L.cutoff L.cutoff L.homotopy) u (e.param z) = reVec (L.apply f z) := by
    rw [show e.fieldMap E L.cutoff L.cutoff L.homotopy u =
        e.fieldMap E L.cutoff L.cutoff L.homotopy (E.projectField u) by
      rw [fieldMap, fieldMap, projectField_idem]]
    exact e.fieldMap_homotopy_param L hbun (projectField_idem u) hf
      (fun y hy => by simp [f, reading, (hχ1 y hy).eq_of_nhds]) hzT
  have hp := L.proj_apply (E.degree a) hf z
  rw [hzero, h0, hproj] at hp
  have ha : (complexMatrix (degreeMatrix E (E.degree a)) (L.apply f z)) a = L.apply f z a := by
    simp [complexMatrix_apply, degreeMatrix, Matrix.diagonal_apply, apply_ite Complex.ofReal]
  rw [hval, reVec_apply, ← ha, hp]
  simp

end

end CubeChart

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} {Q : FieldOp E}

/-- **Local parametrices exist**: near every point of an open set an elliptic complex of fields
has a parametrix with support in the set. -/
theorem IsEllipticComplex.exists_isLocalParametrix (hQ : IsEllipticComplex Q)
    (hμ : IsSmoothPositiveDensity n μ) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∃ H, IsLocalParametrix μ Q U W H := by
  obtain ⟨e, C, hxe, heU, hdom, -, hproj, hbun, hex, hdiff⟩ := hQ.exists_symbolComplex hU hx
  obtain ⟨L⟩ := C.exists_localHomotopy (x₀ := e.coord x)
    ⟨hdom ▸ e.coord_mem x hxe, e.target_subset (e.coord_mem x hxe)⟩ hex
  have hηT := e.tsupport_cutoff_subset_target L hdom
  refine ⟨e.source ∩ e.coord ⁻¹' L.inner,
    e.contMDiffOn_coord.continuousOn.isOpen_inter_preimage e.isOpen_source L.isOpen_inner,
    ⟨hxe, L.mem_inner⟩, e.fieldMap E L.cutoff L.cutoff L.homotopy, ?_⟩
  exact
  { exists_transpose := e.exists_isTransposePair_fieldMap hμ L.isOfOrder_homotopy L.isTest_cutoff
      hηT L.isTest_cutoff hηT
    isHomogeneous := e.isHomogeneousFieldMap_homotopy L hdom hbun hproj
    exists_support := ⟨e.carrier L.cutoff, (e.carrier_subset hηT).trans heU,
      e.isCompact_carrier L.isTest_cutoff, fun u _ h =>
        e.fieldMap_eq_zero_of_eqOn L.isOfOrder_homotopy fun y hy => (h y hy).eq_of_nhds,
      fun u _ y hy => e.fieldMap_eq_zero u hy⟩
    isSmoothingMap_mulField := fun θ hθ hθc hθW =>
      e.isSmoothingMap_remainder_mulField L hdom hbun hdiff hμ hQ.isFieldOperator hθ hθc hθW
    isSmoothingMap_of_disjoint := fun θ₁ θ₂ hθ₁ _ hθ₂ _ hd =>
      e.isSmoothingMap_remainder_of_disjoint L hdom hbun hdiff hμ hQ.isFieldOperator hθ₁ hθ₂ hd }

end BVTheory
