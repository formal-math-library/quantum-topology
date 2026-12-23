/-
An elliptic complex on fields as a complex with symbols in coordinates.
-/
import Canon.Lemmas.Analysis.EllipticTorus.ComplexLaplacian
import Canon.Lemmas.FieldTheory.BV.DiffOp.Chart
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ComplexValues
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.CubeChart
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ProperFieldMap

/-!
# An elliptic complex in coordinates

In coordinates into the cube an elliptic complex on the fields becomes, after complexification, a
complex of operators with smooth coefficients on an open subset of the cube, and its symbols are
exact at every point.

## Main results

* `BVTheory.IsDiffOpOfOrder.exists_complex_form`: the complexified local form of an operator.
* `BVTheory.IsEllipticComplex.exists_symbolComplex`: the complex in coordinates.
-/

open scoped Manifold ContDiff Topology Matrix Nat
open Set Filter EllipticTorus DifferentialOperator

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The projection to the components of one degree, as a matrix. -/
def degreeMatrix (E : FieldBundle n M) (p : ℤ) : Matrix (Fin E.size) (Fin E.size) ℝ :=
  Matrix.diagonal fun a => if E.degree a = p then 1 else 0

/-- The components of one degree. -/
theorem degreeMatrix_mulVec (E : FieldBundle n M) (p : ℤ) (v : Fin E.size → ℝ) (a : Fin E.size) :
    (degreeMatrix E p *ᵥ v) a = if E.degree a = p then v a else 0 := by
  simp [degreeMatrix, Matrix.mulVec_diagonal]

/-- The components of one degree of a map, inside the operator. -/
theorem onDegree_eq (Q : FieldOp E) (p : ℤ) (u : M → Fin E.size → ℝ) :
    Q.onDegree p u = Q fun y => degreeMatrix E p *ᵥ u y :=
  congrArg Q (funext fun y => funext fun a => (degreeMatrix_mulVec E p (u y) a).symm)

/-- The projector commutes with the projections to the degrees. -/
theorem proj_mul_degreeMatrix (E : FieldBundle n M) (x : M) (p : ℤ) :
    E.proj x * degreeMatrix E p = degreeMatrix E p * E.proj x := by
  ext a b
  simp only [degreeMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases eq_or_ne (E.degree a) (E.degree b) with h | h
  · rw [h, mul_comm]
  · simp [E.proj_eq_zero x a b h]

/-- The components of one degree of a smooth map are smooth. -/
theorem contMDiff_degreeMatrix_mulVec (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y => degreeMatrix E p *ᵥ u y :=
  contMDiff_pi_space.2 fun a => by
    simp only [degreeMatrix_mulVec]
    split_ifs
    exacts [contMDiff_pi_space.1 hu a, contMDiff_const]

namespace IsEllipticComplex

variable {Q : FieldOp E}

/-- The part on degree `p` has values of degree `p + 1`. -/
theorem degreeMatrix_onDegree (hQ : IsEllipticComplex Q) (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (y : M) :
    degreeMatrix E (p + 1) *ᵥ Q.onDegree p u y = Q.onDegree p u y := by
  funext a
  rw [degreeMatrix_mulVec]
  split_ifs with h
  · rfl
  · rw [onDegree_eq]
    refine (hQ.isFieldOperator.apply_eq_zero _ (contMDiff_degreeMatrix_mulVec p hu) a y
      fun z c hc => ?_).symm
    rw [degreeMatrix_mulVec, if_neg]
    exact fun hcp => h (by omega)

/-- The parts of neighbouring degrees compose to zero. -/
theorem onDegree_onDegree (hQ : IsEllipticComplex Q) (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    Q.onDegree (p + 1) (Q.onDegree p u) = 0 := by
  rw [onDegree_eq Q (p + 1), funext (hQ.degreeMatrix_onDegree p hu), onDegree_eq]
  exact hQ.apply_apply _ (contMDiff_degreeMatrix_mulVec p hu)

/-- The part on one degree sees only the fields of that degree. -/
theorem onDegree_proj (hQ : IsEllipticComplex Q) (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    Q.onDegree p (E.projectField fun y => degreeMatrix E p *ᵥ u y) = Q.onDegree p u := by
  rw [onDegree_eq, onDegree_eq]
  refine Eq.trans (congrArg Q (funext fun y => ?_))
    (hQ.isFieldOperator.apply_projectField _ (contMDiff_degreeMatrix_mulVec p hu))
  have hd : degreeMatrix E p * degreeMatrix E p = degreeMatrix E p := by
    simp [degreeMatrix, Matrix.diagonal_mul_diagonal]
  simp only [FieldBundle.projectField]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← proj_mul_degreeMatrix, Matrix.mul_assoc, hd]
  exact (Matrix.mulVec_mulVec _ _ _).symm

/-- The values of the part on one degree are fields. -/
theorem proj_onDegree (hQ : IsEllipticComplex Q) (p : ℤ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (y : M) :
    E.proj y *ᵥ Q.onDegree p u y = Q.onDegree p u y := by
  rw [onDegree_eq]
  exact congrFun (hQ.isFieldOperator.projectField_apply _ (contMDiff_degreeMatrix_mulVec p hu)) y

/-- The differential is the sum of its parts. -/
theorem sum_onDegree (hQ : IsEllipticComplex Q) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ∑ p ∈ Finset.univ.image E.degree, Q.onDegree p u = Q u := by
  obtain ⟨r, hr⟩ := hQ.isFieldOperator.isDiffOp
  simp only [onDegree_eq]
  rw [← hr.map_sum _ fun p _ => contMDiff_degreeMatrix_mulVec p hu]
  refine congrArg Q (funext fun y => funext fun a => ?_)
  simp only [Finset.sum_apply, degreeMatrix_mulVec]
  rw [Finset.sum_eq_single (E.degree a) (fun p _ hp => if_neg fun h => hp h.symm)
    fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) h, if_pos rfl]

end IsEllipticComplex

namespace CubeChart

variable (e : CubeChart n M) {N : ℕ}

/-- A complex function on the target is near each point made of two smooth maps on the manifold. -/
theorem exists_parts {F : (Fin n → ℝ) → EuclideanSpace ℂ (Fin N)}
    (hF : ContDiffOn ℝ ∞ F e.target) {z : Fin n → ℝ} (hz : z ∈ e.target) :
    ∃ u w : M → Fin N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u ∧
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ w ∧
        F =ᶠ[𝓝 z] fun y => complexVec (u (e.param y)) + Complex.I • complexVec (w (e.param y)) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 e.isOpen_target z hz
  obtain ⟨b, hb⟩ : ∃ b : ContDiffBump z, b.rOut = R / 2 :=
    ⟨⟨R / 4, R / 2, by positivity, by linarith⟩, rfl⟩
  have hts : tsupport b ⊆ e.target := by
    rw [b.tsupport_eq, hb]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hsm : ∀ T : EuclideanSpace ℂ (Fin N) →L[ℝ] (Fin N → ℝ),
      ContDiff ℝ ∞ fun y => b y • T (F y) := fun T => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport b
    · exact b.contDiff.contDiffAt.smul
        ((T.contDiff.comp_contDiffOn hF).contDiffAt (e.isOpen_target.mem_nhds (hts hy)))
    · refine (contDiffAt_const (c := (0 : Fin N → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with w hw
      simp [hw]
  refine ⟨_, _, e.contMDiff_lift (hsm reVec), e.contMDiff_lift (hsm imVec), ?_⟩
  filter_upwards [e.isOpen_target.eventually_mem hz, b.eventuallyEq_one] with y hy hb1
  rw [e.lift_param _ hy, e.lift_param _ hy, hb1]
  simp [complexVec_reVec_add]

end CubeChart

namespace IsDiffOpOfOrder

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {r : ℕ} {N : ℕ}
  {A : (M → Fin N → ℝ) → M → Fin N → ℝ}

/-- In coordinates into the cube an operator has smooth coefficients. -/
theorem exists_cube_form (h : IsDiffOpOfOrder (𝓡 n) r A) (e : CubeChart n M) :
    ∃ a : (Fin n → ℕ) → (Fin n → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ),
      (∀ α ∈ multiIndices (Fin n) r, ContDiffOn ℝ ∞ (a α) e.target) ∧
      ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → ∀ z ∈ e.target,
        A u (e.param z) = ∑ α ∈ multiIndices (Fin n) r,
          a α z (multiPartial α (fun y => u (e.param y)) z) := by
  have hjet : ∀ z ∈ e.target, IsJetFunctional ℝ r z
      fun g : (Fin n → ℝ) → Fin N → ℝ => A (e.lift g) (e.param z) := by
    intro z hz
    refine ⟨fun f g hf hg => ?_, fun c g hg => ?_, fun γ hγ g hg => ?_⟩
    · have e' : e.lift (fun y => f y + g y) = e.lift f + e.lift g :=
        funext fun x => smul_add _ _ _
      rw [e', h.map_add _ _ (e.contMDiff_lift hf) (e.contMDiff_lift hg)]; rfl
    · have e' : e.lift (fun y => c • g y) = c • e.lift g := funext fun x => smul_comm _ _ _
      rw [e', h.map_smul _ _ (e.contMDiff_lift hg)]; rfl
    · let F : Fin n → M → ℝ := fun i x => e.cutoff x * (e.coord x i - z i)
      have hF : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F i) := fun i =>
        e.contMDiff_cutoff_mul (fun y => y i - z i) ((contDiff_apply ℝ ℝ i).sub contDiff_const)
      have hlen : ((indexList γ).map F).length = r + 1 := by
        rw [List.length_map, length_indexList]; exact hγ
      have hmem : ∀ f ∈ (indexList γ).map F,
          ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ f (e.param z) = 0 := by
        intro f hf
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
        exact ⟨hF i, by simp [F, e.coord_param z hz]⟩
      rw [← h.apply_prod_smul_eq_zero hlen (fun f hf => (hmem f hf).1) (fun f hf => (hmem f hf).2)
        (e.contMDiff_lift hg)]
      refine h.apply_congr_nhds (e.contMDiff_lift ((contDiff_coordMonomial_sub γ z).smul hg))
        ((contMDiff_list_prod fun f hf => (hmem f hf).1).smul (e.contMDiff_lift hg))
        ((e.isOpen_source.eventually_mem (e.param_mem z hz)).mono fun y hy => ?_)
      have hp : ((indexList γ).map F).prod y = coordMonomial γ (e.coord y - z) := by
        rw [Pi.list_prod_apply, List.map_map, coordMonomial, ← prod_map_indexList]
        simp [Function.comp_def, F, e.cutoff_eq_one y hy, Pi.sub_def]
      simp [CubeChart.lift, e.cutoff_eq_one y hy, hp]
  have hsm : ∀ γ ∈ multiIndices (Fin n) r, ∀ v : Fin N → ℝ, ContDiffOn ℝ ∞
      (fun z => A (e.lift fun y => coordMonomial γ y • v) (e.param z)) e.target := fun γ _ v => by
    have hm : ContDiff ℝ ∞ fun y : Fin n → ℝ => coordMonomial γ y • v := by
      simpa using IsJetFunctional.contDiff_monomial_smul_const γ 0 v
    exact (contMDiff_iff_contDiff.1
      ((h.contMDiff_apply _ (e.contMDiff_lift hm)).comp e.contMDiff_param)).contDiffOn
  obtain ⟨a, ha, hform⟩ := exists_smooth_coefficients hjet hsm
  refine ⟨a, ha, fun u hu z hz => ?_⟩
  have hg : ContDiff ℝ ∞ fun y => u (e.param y) :=
    contMDiff_iff_contDiff.1 (hu.comp e.contMDiff_param)
  rw [← hform z hz _ hg]
  exact h.apply_congr_nhds hu (e.contMDiff_lift hg)
    (e.lift_eventuallyEq u (e.param_mem z hz)).symm

/-- **The complexified local form**: an operator with smooth complex coefficients that is the
operator on real and imaginary parts, and whose symbol at a point is that given by powers of
functions that vanish there. -/
theorem exists_complex_form (h : IsDiffOpOfOrder (𝓡 n) r A) (e : CubeChart n M) :
    ∃ (σ : (Fin n → ℝ) → (Fin n → ℝ) →
        EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
      (op : ((Fin n → ℝ) → EuclideanSpace ℂ (Fin N)) → (Fin n → ℝ) → EuclideanSpace ℂ (Fin N)),
      HasSymbol e.target r σ op ∧
      ∀ F, ContDiffOn ℝ ∞ F e.target → ∀ u w : M → Fin N → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ w →
        ∀ z ∈ e.target,
          (F =ᶠ[𝓝 z] fun y => complexVec (u (e.param y)) + Complex.I • complexVec (w (e.param y))) →
          op F z = complexVec (A u (e.param z)) + Complex.I • complexVec (A w (e.param z)) := by
  classical
  obtain ⟨a, ha, hform⟩ := h.exists_cube_form e
  let c : (Fin n → ℕ) → (Fin n → ℝ) → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    fun α z => if α ∈ multiIndices (Fin n) r then
      complexMatrix (LinearMap.toMatrix' (a α z).toLinearMap) else 0
  refine ⟨_, fun F z => ∑ α ∈ multiIndices (Fin n) r, c α z (multiPartial α F z),
    ⟨c, fun α => ?_, fun F _ z _ => rfl, fun _ _ _ => rfl⟩, fun F _ u w hu hw z hz hFz => ?_⟩
  · by_cases hα : α ∈ multiIndices (Fin n) r
    · simp only [c, if_pos hα]
      refine contDiffOn_complexMatrix fun i j => ?_
      simp only [LinearMap.toMatrix'_apply]
      exact contDiffOn_pi.1 ((ha α hα).clm_apply contDiffOn_const) i
    · simp only [c, if_neg hα]
      exact contDiffOn_const
  · have hg : ∀ {v : M → Fin N → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v →
        ContDiff ℝ ∞ fun y => v (e.param y) := fun hv =>
      contMDiff_iff_contDiff.1 (hv.comp e.contMDiff_param)
    have hcu : ContDiff ℝ ∞ fun y => complexVec (u (e.param y)) :=
      complexVec.contDiff.comp (hg hu)
    have hcw₀ : ContDiff ℝ ∞ fun y => complexVec (w (e.param y)) :=
      complexVec.contDiff.comp (hg hw)
    have hcw : ContDiff ℝ ∞ fun y => Complex.I • complexVec (w (e.param y)) :=
      hcw₀.const_smul Complex.I
    simp only [hform u hu z hz, hform w hw z hz, _root_.map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [multiPartial_eq_of_eventuallyEq α hFz,
      multiPartial_fun_add isOpen_univ α hcu.contDiffOn hcw.contDiffOn (mem_univ z)]
    dsimp only
    rw [multiPartial_const_smul isOpen_univ α Complex.I hcw₀.contDiffOn (mem_univ z),
      multiPartial_clm_comp isOpen_univ α complexVec (hg hu).contDiffOn (mem_univ z)]
    dsimp only
    rw [multiPartial_clm_comp isOpen_univ α complexVec (hg hw).contDiffOn (mem_univ z)]
    simp only [c, if_pos hα, complexMatrix_add_I_smul, LinearMap.toMatrix'_mulVec]
    rfl

end IsDiffOpOfOrder

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {Q : FieldOp E}

/-- **An elliptic complex in coordinates**: near every point, inside a given open set, a complex
with symbols on the coordinates that is the differential on real and imaginary parts and has
exact symbols at the point. -/
theorem IsEllipticComplex.exists_symbolComplex (hQ : IsEllipticComplex Q) {U : Set M}
    (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ (e : CubeChart n M) (C : SymbolComplex (Fin n) (EuclideanSpace ℂ (Fin E.size))),
      x ∈ e.source ∧ e.source ⊆ U ∧ C.domain = e.target ∧
      C.degrees = Finset.univ.image E.degree ∧
      (∀ p, C.proj p = complexMatrix (degreeMatrix E p)) ∧
      (∀ z, C.bundle z = complexMatrix (E.proj (e.param z))) ∧
      C.IsExactAt (e.coord x) ∧
      ∀ F, ContDiffOn ℝ ∞ F e.target → ∀ u w : M → Fin E.size → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w →
        ∀ z ∈ e.target,
          (F =ᶠ[𝓝 z] fun y => complexVec (u (e.param y)) + Complex.I • complexVec (w (e.param y))) →
          C.diff F z = complexVec (Q u (e.param z)) + Complex.I • complexVec (Q w (e.param z)) := by
  obtain ⟨e, hxe, heU⟩ := exists_cubeChart (n := n) hU hx
  obtain ⟨r, hr, hexact⟩ := hQ.exists_orders
  choose σ op hσ hop using fun p => (hr p).exists_complex_form e
  have hsq : ∀ p, degreeMatrix E p * degreeMatrix E p = degreeMatrix E p := fun p => by
    simp [degreeMatrix, Matrix.diagonal_mul_diagonal]
  let C : SymbolComplex (Fin n) (EuclideanSpace ℂ (Fin E.size)) :=
  { domain := e.target
    isOpen_domain := e.isOpen_target
    degrees := Finset.univ.image E.degree
    proj := fun p => complexMatrix (degreeMatrix E p)
    proj_self := fun p v => by rw [complexMatrix_mul, hsq]
    proj_ne := fun p q hpq v => by
      rw [complexMatrix_mul, show degreeMatrix E p * degreeMatrix E q = 0 from ?_]
      · simp
      · rw [degreeMatrix, degreeMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
        congr 1
        funext a
        split_ifs <;> simp_all
    adjoint_proj := fun p => adjoint_complexMatrix (Matrix.diagonal_transpose _)
    proj_eq_zero := fun p hp => by
      rw [show degreeMatrix E p = 0 from ?_, complexMatrix_zero]
      ext a b
      simp [degreeMatrix, Matrix.diagonal_apply]
      intro _ h
      exact hp (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    sum_proj := fun v => PiLp.ext fun a => by
      simp only [WithLp.ofLp_sum, Finset.sum_apply, complexMatrix_apply, degreeMatrix,
        Matrix.diagonal_apply]
      rw [Finset.sum_eq_single (E.degree a)
        (fun p _ hp => by simp [Ne.symm hp])
        fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) h]
      simp [apply_ite Complex.ofReal]
    bundle := fun z => complexMatrix (E.proj (e.param z))
    contDiffOn_bundle := contDiffOn_complexMatrix fun a b => (contMDiff_iff_contDiff.1
      ((E.contMDiff_proj a b).comp e.contMDiff_param)).contDiffOn
    bundle_self := fun z _ v => by rw [complexMatrix_mul, E.proj_mul_proj]
    adjoint_bundle := fun z _ => adjoint_complexMatrix (E.proj_transpose _)
    bundle_proj := fun z _ p v => by
      rw [complexMatrix_mul, complexMatrix_mul, proj_mul_degreeMatrix]
    order := r
    op := op
    symbol := σ
    hasSymbol := hσ
    op_sandwich := fun p F hF z hz => by
      obtain ⟨u, w, hu, hw, he⟩ := e.exists_parts hF hz
      have hu' := contMDiff_projectField (contMDiff_degreeMatrix_mulVec p hu)
      have hw' := contMDiff_projectField (contMDiff_degreeMatrix_mulVec p hw)
      have hG : ContDiffOn ℝ ∞ (fun y => complexMatrix (E.proj (e.param y))
          (complexMatrix (degreeMatrix E p) (F y))) e.target :=
        contDiffOn_clm_apply_real (contDiffOn_complexMatrix fun a b => (contMDiff_iff_contDiff.1
          ((E.contMDiff_proj a b).comp e.contMDiff_param)).contDiffOn)
          (contDiffOn_clm_apply_real contDiffOn_const hF)
      dsimp only
      rw [hop p F hF u w hu hw z hz he, hop p _ hG _ _ hu' hw' z hz
        (he.mono fun y hy => by
          simp only [hy, complexMatrix_add_I_smul, FieldBundle.projectField])]
      simp only [complexMatrix_add_I_smul, hQ.onDegree_proj p hu,
        hQ.onDegree_proj p hw, hQ.degreeMatrix_onDegree p hu, hQ.degreeMatrix_onDegree p hw,
        hQ.proj_onDegree p hu, hQ.proj_onDegree p hw]
    op_op := fun p F hF z hz => by
      obtain ⟨u, w, hu, hw, he⟩ := e.exists_parts hF hz
      rw [hop (p + 1) _ ((hσ p).contDiffOn e.isOpen_target hF) _ _
        ((hr p).contMDiff_apply u hu) ((hr p).contMDiff_apply w hw) z hz
        ((he.eventuallyEq_nhds.and (e.isOpen_target.eventually_mem hz)).mono fun y hy =>
          hop p F hF u w hu hw y hy.2 hy.1), hQ.onDegree_onDegree p hu, hQ.onDegree_onDegree p hw]
      simp }
  refine ⟨e, C, hxe, heU, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_, fun F hF u w hu hw z hz he => ?_⟩
  · intro ξ hξ p v hv hv0
    have hz₀ : e.coord x ∈ e.target := e.coord_mem x hxe
    have hxz : e.param (e.coord x) = x := e.param_coord x hxe
    let ℓ : (Fin n → ℝ) → ℝ := fun y => ∑ i, ξ i * (y i - e.coord x i)
    have hℓ : ContDiff ℝ ∞ ℓ :=
      ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)
    let f : M → ℝ := fun y => e.cutoff y * ℓ (e.coord y)
    have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := e.contMDiff_cutoff_mul ℓ hℓ
    have hfz : (fun y => f (e.param y)) =ᶠ[𝓝 (e.coord x)] ℓ :=
      (e.isOpen_target.eventually_mem hz₀).mono fun y hy => by
        simp [f, e.cutoff_eq_one _ (e.param_mem y hy), e.coord_param y hy]
    have hfx : f x = 0 := by simp [f, ℓ]
    have hdf : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 := fun h0 => by
      have h1 : fderiv ℝ ℓ (e.coord x) = 0 := by
        have hc := mfderiv_comp (e.coord x) ((hf (e.param (e.coord x))).mdifferentiableAt (by simp))
          ((e.contMDiff_param (e.coord x)).mdifferentiableAt (by simp))
        have h0' : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (e.param (e.coord x)) = 0 := by rw [hxz]; exact h0
        rw [h0', ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv] at hc
        rw [← hfz.fderiv_eq]
        exact hc
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      let L : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, ξ i • ContinuousLinearMap.proj i
      have eℓ : ℓ = fun y => L y - L (e.coord x) := funext fun y => by
        simp [ℓ, L, mul_sub, Finset.sum_sub_distrib]
      rw [eℓ, fderiv_sub_const, L.fderiv] at h1
      have h2 := congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T (Pi.single i 1)) h1
      simp [L, Pi.single_apply] at h2
      exact hi h2
    -- the symbol on a real vector is the iterated commutator
    have key : ∀ (q : ℤ) (b : Fin E.size → ℝ), ((r q) ! : ℂ) • σ q (e.coord x) ξ (complexVec b) =
        complexVec ((Q.onDegree q).symbol (r q) f x b) := fun q b => by
      have hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞
          ((List.replicate (r q) f).prod • fun _ => b : M → Fin E.size → ℝ) :=
        (contMDiff_list_prod fun g hg => by rwa [List.eq_of_mem_replicate hg]).smul contMDiff_const
      have hF : ContDiffOn ℝ ∞ (fun y => ℓ y ^ r q • complexVec b) e.target :=
        ((hℓ.pow _).smul contDiff_const).contDiffOn
      rw [← (hσ q).apply_linear_pow hz₀ ξ (complexVec b),
        hop q _ hF _ 0 hu contMDiff_const _ hz₀ (hfz.mono fun y hy => by
          simp only [Pi.smul_apply', List.prod_replicate, Pi.pow_apply, hy, Pi.zero_apply,
            map_zero, smul_zero, add_zero, map_smul]), hxz, (hr q).map_zero,
        FieldOp.symbol, iteratedCommutator_apply_of_eq_zero _ x
          (fun g hg => by rw [List.eq_of_mem_replicate hg]; exact hfx)]
      simp
    have hfix : ∀ (b c : Fin E.size → ℝ), C.fibre p (e.coord x) (complexVec b +
        Complex.I • complexVec c) = complexVec b + Complex.I • complexVec c →
        (E.proj x *ᵥ b = b ∧ ∀ a, E.degree a ≠ p → b a = 0) ∧
          E.proj x *ᵥ c = c ∧ ∀ a, E.degree a ≠ p → c a = 0 := fun b c hbc => by
      simp only [SymbolComplex.fibre_apply, C, complexMatrix_add_I_smul, hxz] at hbc
      have h2 : ∀ d : Fin E.size → ℝ, E.proj x *ᵥ (degreeMatrix E p *ᵥ d) = d →
          E.proj x *ᵥ d = d ∧ ∀ a, E.degree a ≠ p → d a = 0 := fun d hd => by
        refine ⟨?_, fun a ha => ?_⟩
        · conv_lhs => rw [← hd, Matrix.mulVec_mulVec, E.proj_mul_proj]
          exact hd
        · rw [← hd, Matrix.mulVec_mulVec, proj_mul_degreeMatrix, ← Matrix.mulVec_mulVec,
            degreeMatrix_mulVec, if_neg ha]
      exact ⟨h2 b (complexVec_add_I_smul_inj hbc).1, h2 c (complexVec_add_I_smul_inj hbc).2⟩
    rw [← complexVec_reVec_add v] at hv hv0
    obtain ⟨⟨hb, hb'⟩, hc, hc'⟩ := hfix _ _ hv
    have h0 := congrArg (((r p) ! : ℂ) • ·) hv0
    simp only [C, map_add, map_smul, smul_add, smul_comm _ Complex.I, smul_zero, key] at h0
    obtain ⟨h0b, h0c⟩ : (Q.onDegree p).symbol (r p) f x (reVec v) = 0 ∧
        (Q.onDegree p).symbol (r p) f x (imVec v) = 0 :=
      ⟨by simpa using congrArg reVec h0, by simpa using congrArg imVec h0⟩
    obtain ⟨b, hbw⟩ := hexact x f hf hdf p _ hb hb' h0b
    obtain ⟨c, hcw⟩ := hexact x f hf hdf p _ hc hc' h0c
    refine ⟨((r (p - 1)) ! : ℂ) • (complexVec b + Complex.I • complexVec c), ?_⟩
    simp only [C, map_add, map_smul, smul_add, smul_comm _ Complex.I, key, hbw, hcw]
    exact complexVec_reVec_add v
  · simp only [SymbolComplex.diff, C]
    rw [Finset.sum_congr rfl fun p _ => hop p F hF u w hu hw z hz he, Finset.sum_add_distrib,
      ← Finset.smul_sum, ← _root_.map_sum, ← _root_.map_sum, ← hQ.sum_onDegree hu,
      ← hQ.sum_onDegree hw, Finset.sum_apply, Finset.sum_apply]

end BVTheory
