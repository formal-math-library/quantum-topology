/-
The linearised Seiberg-Witten operator on smooth sections of the spinor bundle.
-/
import Canon.Lemmas.Checks.SeibergWitten.Configuration
import Canon.Lemmas.Checks.SeibergWitten.Linearization
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.SeibergWitten.Cylinder.KernelSmoothness
import Canon.Lemmas.SeibergWitten.Reduction.Intertwining
import Canon.Lemmas.SpectralFlow.Agreement

/-!
# The linearised operator on the spinor bundle

The linearised Seiberg-Witten operator with gauge fixing `T_(s,A)` acts on smooth triples of a
section of the spinor bundle, a one-form and a function.  In the frame model it acts on classes of
functions.  The eigenvectors there are the classes of the smooth ones, so the operators `T_(t s,A)`
have the same spectral flow.

## Main definitions and results

* `Checks.SeibergWitten.linearizedPMap`: the operator on smooth triples.
* `Checks.SeibergWitten.eigenspace_linearizationPath_eq_map`: the eigenvectors.
* `Checks.SeibergWitten.isSpectralFlow_linearizationPath_iff`: the spectral flow.
-/

open Bundle Set Module Quaternion Manifold MeasureTheory SeibergWitten Manifold.FrameHodge
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- The linearised operator of the frame model is continuous on smooth triples. -/
theorem continuous_linearizationSymbol
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {f : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ w) :
    Continuous fun x => linearizationSymbol he u x (f x).1 (f x).2
      (w x, fun i => frameDeriv e i w x) := by
  have he' : ∀ i, CMDiff ∞ (T% (e i)) := fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  refine (tripleEquiv.symm.continuous.comp ((((Cylinder.contMDiff_linearizationField (he := he)
    hu hf).continuous.clm_apply hw.continuous).add
      (continuous_finsetSum Finset.univ fun i _ => doubleFunction.continuous.comp
        ((frameClifford i).continuous.comp (doubleFunction.continuous.comp
          (tripleEquiv.continuous.comp (contMDiff_frameDeriv (he' i) hw).continuous))))))).congr
            fun x => ?_
  rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_eq, linearizationSymbol_eq_add]
  simp [Cylinder.linearizationField, baseAt_apply]

section Linear

variable [BoundarylessManifold I M]

/-- The linearised operator is linear on smooth triples. -/
theorem linearizedOperator_add_smul (cov : ComplexVectorBundle.Connection I F S)
    (s : (x : M) → S x) (r : ℝ) {φ φ' : (x : M) → S x} (hφ : CMDiff ∞ (T% φ))
    (hφ' : CMDiff ∞ (T% φ')) {θ θ' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) (hθ' : IsSmoothForm I θ') {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f') (x : M) :
    linearizedOperator he c cov s (φ + r • φ') (θ + r • θ') (f + r • f') x =
      linearizedOperator he c cov s φ θ f x + r • linearizedOperator he c cov s φ' θ' f' x := by
  have h1 : cov.toFun (φ + r • φ') x = cov.toFun φ x + r • cov.toFun φ' x := by
    have hr : CMDiff ∞ (T% (r • φ')) := hφ'.const_smul_section
    rw [cov.isCovariantDerivativeOnUniv.add ((hφ x).mdifferentiableAt (by simp))
      ((hr x).mdifferentiableAt (by simp)), cov.isCovariantDerivativeOnUniv.smul_const r
        ((hφ' x).mdifferentiableAt (by simp))]
  have h2 : ∀ (i : Fin 3) {a b : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ a → ContMDiff I 𝓘(ℝ) ∞ b →
      frameDeriv e i (fun y => a y + r * b y) x = frameDeriv e i a x + r * frameDeriv e i b x :=
    fun i a b ha hb => by
    have h := (hb x).mdifferentiableAt (n := ∞) (by simp)
    change mfderiv I 𝓘(ℝ) (a + r • b) x (e i x) = _
    rw [mfderiv_add ((ha x).mdifferentiableAt (by simp)) (h.const_smul r), const_smul_mfderiv h]
    rfl
  have h3 := fun i => hθ.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
  have h4 := fun i => hθ'.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
  have h5 : codifferential he (fun i y => θ y ![e i y] + r * θ' y ![e i y]) x =
      codifferential he (fun i y => θ y ![e i y]) x +
        r * codifferential he (fun i y => θ' y ![e i y]) x := by
    simp only [codifferential, h2 _ (h3 _) (h4 _), mul_neg, Finset.mul_sum, ← neg_add,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have h6 : extDeriv I (θ + r • θ') x = extDeriv I θ x + r • extDeriv I θ' x := by
    rw [Manifold.extDeriv_add hθ (hθ'.const_smul r), Manifold.extDeriv_smul]
    rfl
  have h7 : ∑ i, (θ + r • θ') x ![e i x] • e i x =
      ∑ i, θ x ![e i x] • e i x + r • ∑ i, θ' x ![e i x] • e i x := by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
    rfl
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizedOperator, h1, h7]
    simp only [Pi.add_apply, Pi.smul_apply, _root_.add_apply, _root_.smul_apply, map_add,
      LinearMap.map_smul_of_tower, add_smul, smul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum,
      LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_sub, Prod.fst_add, Prod.smul_fst,
      smul_comm r]
    abel
  · change -(1 / 2) * (⟪φ x + r • φ' x, c x (e k x) (s x)⟫_ℂ).im -
      extDeriv I (θ + r • θ') x ![e (k + 1) x, e (k + 2) x] +
        2 * frameDeriv e k (fun y => f y + r * f' y) x = _
    rw [h6, h2 k hf hf', inner_add_left, ← Complex.coe_smul, inner_smul_left]
    simp [linearizedOperator]
    ring
  · change 2 * codifferential he (fun i y => θ y ![e i y] + r * θ' y ![e i y]) x -
      (⟪s x, φ x + r • φ' x⟫_ℂ).im = _
    rw [h5, inner_add_right, ← Complex.coe_smul, inner_smul_right]
    simp [linearizedOperator]
    ring

end Linear

section Operator

variable [BoundarylessManifold I M]

variable (I F S) in
/-- The smooth triples of a section of `S`, a one-form and a function, in the space of all
triples. -/
def smoothTriples : Submodule ℝ
    (((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ)) where
  carrier := {v | CMDiff ∞ (T% v.1) ∧ IsSmoothForm I v.2.1 ∧ ContMDiff I 𝓘(ℝ) ∞ v.2.2}
  add_mem' hv hw := ⟨hv.1.add_section hw.1, hv.2.1.add hw.2.1, hv.2.2.add hw.2.2⟩
  zero_mem' := ⟨Bundle.contMDiff_zeroSection ℝ S, isSmoothForm_zero, contMDiff_const⟩
  smul_mem' r v hv := by
    have h : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => r := contMDiff_const
    exact ⟨hv.1.const_smul_section, hv.2.1.const_smul r, h.smul hv.2.2⟩

/-- The linearised Seiberg-Witten operator on smooth triples, with the one-form of the values given
by its components in the frame. -/
def linearizedMap (he : IsLocalFrameOn I E ∞ e univ)
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x)
    (cov : ComplexVectorBundle.Connection I F S) (s : (x : M) → S x) :
    smoothTriples I F S →ₗ[ℝ] (x : M) → S x × (Fin 3 → ℝ) × ℝ where
  toFun v := linearizedOperator he c cov s v.1.1 v.1.2.1 v.1.2.2
  map_add' v w := funext fun x => by
    simpa using linearizedOperator_add_smul (he := he) (c := c) cov s 1 v.2.1 w.2.1 v.2.2.1 w.2.2.1
      v.2.2.2 w.2.2.2 x
  map_smul' r v := funext fun x => by
    have h := fun r => linearizedOperator_add_smul (he := he) (c := c) cov s r
      (0 : smoothTriples I F S).2.1 v.2.1 (0 : smoothTriples I F S).2.2.1 v.2.2.1
      (0 : smoothTriples I F S).2.2.2 v.2.2.2 x
    have h0 : linearizedOperator he c cov s 0 0 0 x = 0 := by simpa using h 1
    simpa [h0] using h r

/-- The triple of a section, a one-form given by its components in the frame, and a function. -/
def tripleOfFrame (he : IsLocalFrameOn I E ∞ e univ) (S : M → Type*) [∀ x, NormedAddCommGroup (S x)]
    [∀ x, InnerProductSpace ℂ (S x)] : ((x : M) → S x × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ]
      ((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ) where
  toFun v := (fun x => (v x).1, ofFrame he fun k x => (v x).2.1 k, fun x => (v x).2.2)
  map_add' v w := by
    refine Prod.ext rfl (Prod.ext (funext fun x => ContinuousAlternatingMap.ext fun m => ?_) rfl)
    change ∑ k, he.coeff k x (m 0) • ((v x).2.1 k + (w x).2.1 k) =
      ∑ k, he.coeff k x (m 0) • (v x).2.1 k + ∑ k, he.coeff k x (m 0) • (w x).2.1 k
    simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    refine Prod.ext rfl (Prod.ext (funext fun x => ContinuousAlternatingMap.ext fun m => ?_) rfl)
    change ∑ k, he.coeff k x (m 0) • (r * (v x).2.1 k) =
      r * ∑ k, he.coeff k x (m 0) • (v x).2.1 k
    simp only [smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- The linearised Seiberg-Witten operator with gauge fixing `T_(s,A)`, as an operator on triples of
a section, a one-form `i θ` and a function `i f` whose domain are the smooth triples. -/
def linearizedPMap (he : IsLocalFrameOn I E ∞ e univ)
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x)
    (cov : ComplexVectorBundle.Connection I F S) (s : (x : M) → S x) :
    (((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ)) →ₗ.[ℝ]
      ((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ) where
  domain := smoothTriples I F S
  toFun := tripleOfFrame he S ∘ₗ linearizedMap he c cov s

/-- The eigenvectors of the operator on smooth triples. -/
theorem mem_eigenspace_linearizedPMap_iff {cov : ComplexVectorBundle.Connection I F S}
    {s : (x : M) → S x} {μ : ℝ}
    {v : ((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ)} :
    v ∈ SpectralFlow.eigenspace (linearizedPMap he c cov s) μ ↔ v ∈ smoothTriples I F S ∧
      ∀ x, linearizedOperator he c cov s v.1 v.2.1 v.2.2 x =
        μ • (v.1 x, fun i => v.2.1 x ![e i x], v.2.2 x) := by
  rw [SpectralFlow.mem_eigenspace]
  refine ⟨fun ⟨hd, hv⟩ => ⟨hd, fun x => ?_⟩, fun ⟨hd, hv⟩ => ⟨hd, ?_⟩⟩
  · exact Prod.ext (congrArg (fun v => v.1 x) hv) (Prod.ext (funext fun i =>
      (ofFrame_apply_frame he _ i x).symm.trans (congrArg (fun v => v.2.1 x ![e i x]) hv))
        (congrArg (fun v => v.2.2 x) hv))
  · refine Prod.ext (funext fun x => congrArg Prod.fst (hv x)) (Prod.ext (funext fun x =>
      form_ext_frame he fun m => ?_) (funext fun x => congrArg (·.2.2) (hv x)))
    rw [show (fun i => e (m i) x) = ![e (m 0) x] from funext fun i => by
      rw [Subsingleton.elim i 0]; rfl]
    exact (ofFrame_apply_frame he _ _ x).trans (congrFun (congrArg (·.2.1) (hv x)) (m 0))

/-- The class in the frame model of a triple of a section, a one-form and a function. -/
def tripleClass [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (e : Fin 3 → (x : M) → TangentSpace I x) (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x) :
    (((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ)) →ₗ[ℝ]
      (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun v := ((fun x => ((Φ x).symm (v.1 x), (fun i => v.2.1 x ![e i x]), v.2.2 x) :
    M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
  map_add' v w := by
    rw [← Filter.Germ.coe_add]
    exact congrArg _ (funext fun x => by simp; rfl)
  map_smul' r v := by
    rw [RingHom.id_apply, ← Filter.Germ.coe_smul]
    exact congrArg _ (funext fun x => by simp; rfl)

end Operator

section Closed

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {cov : ComplexVectorBundle.Connection I F S} {a : M → Fin 3 → ℝ} {s : (x : M) → S x}

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I]
  [T2Space M] [CompactSpace M] in
/-- A smooth triple whose class is zero is zero. -/
theorem eq_zero_of_tripleClass_eq_zero (h : IsFrameModel F he c u Φ)
    {v : ((x : M) → S x) × ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) × (M → ℝ)}
    (hv : v ∈ smoothTriples I F S) (h0 : tripleClass e Φ v = 0) : v = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x i => v.2.1 x ![e i x] :=
    contMDiff_pi_space.2 fun i =>
      hv.2.1.contMDiff_apply_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
  have h1 := ((h.contMDiff_symm hv.1).prodMk_space (hb.prodMk_space hv.2.2)).continuous
  replace h1 := (h1.ae_eq_iff_eq (frameVolume e) continuous_const).1 (Filter.Germ.coe_eq.1 h0)
  refine Prod.ext (funext fun x => (Φ x).symm.map_eq_zero_iff.1 (congrArg Prod.fst (congrFun h1 x)))
    (Prod.ext (funext fun x => form_ext_frame he fun m => ?_)
      (funext fun x => congrArg (·.2.2) (congrFun h1 x)))
  rw [show (fun i => e (m i) x) = ![e (m 0) x] from funext fun i => by
    rw [Subsingleton.elim i 0]; rfl]
  exact congrFun (congrArg (·.2.1) (congrFun h1 x)) (m 0)

/-- **Eigenvectors on the spinor bundle.**  The eigenvectors of the linearised operator of the frame
model are the classes of the smooth eigenvectors on the spinor bundle. -/
theorem eigenspace_linearizationPath_eq_map (h : IsFrameModel F he c u Φ)
    (ha : IsGaugeField he u Φ cov a) (hs : CMDiff ∞ (T% s)) (t μ : ℝ) :
    SpectralFlow.eigenspace (linearizationPath he u (configuration h hs ha.contMDiff) t) μ =
      (SpectralFlow.eigenspace (linearizedPMap he c cov (t • s)) μ).map (tripleClass e Φ) := by
  have := isOpenPosMeasure_frameVolume he
  have hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0 :=
    ⟨h.contMDiff_field, h.field_ne_zero⟩
  have he' : ∀ i, CMDiff ∞ (T% (e i)) := fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  have hC := coeFn_smoothJet he ((h.contMDiff_symm hs).prodMk_space ha.contMDiff)
  have hts : CMDiff ∞ (T% (t • s)) := hs.const_smul_section
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun x => ((Φ x).symm ((t • s) x), a x) :=
    (h.contMDiff_symm hts).prodMk_space ha.contMDiff
  have hsymm : ∀ x, (Φ x).symm ((t • s) x) = t • (Φ x).symm (s x) := fun x =>
    (Φ x).symm.map_smul t (s x)
  ext g
  rw [Submodule.mem_map, linearizationPath, mem_eigenspace_linearizationOperator_iff]
  constructor
  · rintro ⟨J, rfl, hJ⟩
    have hJ' : ∀ᵐ x ∂frameVolume e, linearizationSymbol he u x ((Φ x).symm ((t • s) x)) (a x)
        (J.1 x) = μ • (J.1 x).1 := by
      filter_upwards [Filter.Germ.coe_eq.1 hJ, hC] with x hx hx'
      have h1 : linearizationSymbol he u x (t • ((configuration h hs ha.contMDiff).1 x).1.1)
        ((configuration h hs ha.contMDiff).1 x).1.2 (J.1 x) = μ • (J.1 x).1 := hx
      rw [configuration, hx'] at h1
      rw [hsymm, h1]
    obtain ⟨w, hw, hJw⟩ := Cylinder.exists_contMDiff_of_linearizationSymbol_eq_smul hu hf J μ hJ'
    have h0 := ((continuous_linearizationSymbol hu hf hw).ae_eq_iff_eq (frameVolume e)
      (hw.continuous.const_smul μ)).1 (by
        filter_upwards [hJ', hJw] with x hx hx'
        rw [← hx', hx, hx']
        rfl)
    have hφ := (h.contMDiff_iff _).2
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).contMDiff.comp hw)
    have hb : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => (w x).2.1 i := fun i =>
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))).contMDiff.comp hw
    have hf' : ContMDiff I 𝓘(ℝ) ∞ fun x => (w x).2.2 :=
      ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).contMDiff.comp hw
    have hθ := isSmoothForm_ofFrame he hb
    refine ⟨(fun x => Φ x (w x).1, ofFrame he fun k x => (w x).2.1 k, fun x => (w x).2.2),
      mem_eigenspace_linearizedPMap_iff.2 ⟨⟨hφ, hθ, hf'⟩, fun x => ?_⟩, ?_⟩
    · have h1 : linearizationSymbol he u x ((Φ x).symm ((t • s) x)) (a x)
        (w x, fun i => frameDeriv e i w x) = μ • w x := congrFun h0 x
      rw [hsymm] at h1
      refine (ha.linearizationSymbol_eq h (t • s) hφ hθ hf' x).symm.trans ?_
      simp [h1]
    · rw [sobolevInclusion_eq_coe_of_ae he J hJw]
      refine congrArg _ (funext fun y => ?_)
      simp
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hd, hv⟩ := mem_eigenspace_linearizedPMap_iff.1 hv
    have hJ : ∀ᵐ x ∂frameVolume e, (variation h hd.1 hd.2.1 hd.2.2).1 x = _ := coeFn_smoothJet he
      ((h.contMDiff_symm hd.1).prodMk_space ((contMDiff_pi_space.2
        fun i => hd.2.1.contMDiff_apply_vectorField (he' i)).prodMk_space hd.2.2))
    refine ⟨variation h hd.1 hd.2.1 hd.2.2, sobolevInclusion_eq_coe_of_ae he _ hJ, ?_⟩
    rw [sobolevInclusion_eq_coe_of_ae he _ hJ, linearization_eq_coe_of_ae he _ _ _ _ hJ]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hC] with x hx
    rw [configuration, hx]
    refine ((Φ x).prodCongr (LinearEquiv.refl ℝ ((Fin 3 → ℝ) × ℝ))).injective ?_
    have h1 := ha.linearizationSymbol_eq h (t • s) hd.1 hd.2.1 hd.2.2 x
    rw [hsymm] at h1
    exact (h1.trans (hv x)).trans (by simp)

/-- The operators `T_(t s, A)` have the same spectral flow on smooth triples and in the frame
model. -/
theorem isSpectralFlow_linearizationPath_iff (h : IsFrameModel F he c u Φ)
    (ha : IsGaugeField he u Φ cov a) (hs : CMDiff ∞ (T% s)) {α β : ℝ} {m : ℤ} :
    SpectralFlow.IsSpectralFlow (linearizationPath he u (configuration h hs ha.contMDiff)) α β m ↔
      SpectralFlow.IsSpectralFlow (fun t => linearizedPMap he c cov (t • s)) α β m :=
  SpectralFlow.isSpectralFlow_iff_of_map (tripleClass e Φ)
    (fun _ _ hv h0 => eq_zero_of_tripleClass_eq_zero h hv h0)
    fun t μ => eigenspace_linearizationPath_eq_map h ha hs t μ

end Closed

end Checks.SeibergWitten
