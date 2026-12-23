/-
The density with which the pairing of a classical field theory is written.
-/
import Canon.FieldTheory.BV.Observables
import Canon.Lemmas.FieldTheory.BV.DensitySections
import Canon.Lemmas.FurtherTheory.BV.LocalFunctional
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerDensity
import Canon.Lemmas.FurtherTheory.FieldTheory.QuantumObservables.ClassicalLimitDifferential

/-!
# The density of a pairing

A pairing of fields with values in densities is written as a smooth positive density and a matrix.
This is a choice of notation: every other smooth positive density does as well, if the matrix is
divided by the quotient of the two densities.  The antibracket, the classical theory and the
differential of its observables stay the same.

## Main definitions

* `BVTheory.PairedBundle.scaleDensity`, `BVTheory.ClassicalTheory.scaleDensity`: the same fields and
  the same theory, written with another density.

## Main results

* `BVTheory.pairingIntegral_scaleDensity`: the pairing is the same.
* `BVTheory.bracketId_scaleDensity`: so is the antibracket.
* `BVTheory.ClassicalTheory.isObservableDifferential_scaleDensity_iff`: so is the differential of
  the observables.
* `BVTheory.ClassicalTheory.exists_scaleDensity_density_eq`: every density can be taken.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set
open FurtherTheory.QuantumObservables (isTestKernel_firstSlice isTestKernel_reindex_perm)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

section Multiple

variable {k : ℕ} {F : Functional E k} {a : ℝ}

/-- A multiple of a functional has the same support. -/
theorem distSupport_const_smul (ha : a ≠ 0) : distSupport (a • F) = distSupport F := by
  ext x
  simp [distSupport, ha]

/-- A multiple of a functional is one, also without compact support. -/
theorem IsDistribution.const_smul (hF : IsDistribution F) (ha : a ≠ 0) :
    IsDistribution (a • F) := by
  have hs := distSupport_const_smul (F := F) ha
  have h (s : Kernel E k) : IsAdmissible (a • F) s ↔ IsAdmissible F s := by
    rw [IsAdmissible, hs, IsAdmissible]
  refine ⟨fun s t h₁ h₂ => ?_, fun c s h₁ => ?_, fun s h₁ => ?_, fun s h₁ h₂ => ?_, fun s h₁ => ?_,
    fun m σ h₁ h₂ => ?_⟩
  · simp [hF.map_add s t ((h s).1 h₁) ((h t).1 h₂), mul_add]
  · simp [hF.map_smul c s ((h s).1 h₁), mul_left_comm]
  · simp [hF.apply_of_not_isAdmissible s fun h' => h₁ ((h s).2 h')]
  · simp [hF.apply_of_disjoint s ((h s).1 h₁) (hs ▸ h₂)]
  · simp [hF.apply_projectKernel s ((h s).1 h₁)]
  · exact contDiff_const.mul (hF.contDiff_family m σ h₁ (hs ▸ h₂))

end Multiple

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {f : M → ℝ}

/-- The measure `f μ`. -/
abbrev scaleDensity (f : M → ℝ) (μ : Measure M) : Measure M :=
  μ.withDensity fun x => ENNReal.ofReal (f x)

variable (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, 0 < f x)
include hf hf0

/-- The function that presents `f μ` in a chart. -/
theorem isChartDensity_scaleDensity [IsManifold (𝓡 n) ∞ M] {x₀ : M}
    {ρ τ : EuclideanSpace ℝ (Fin n) → ℝ} (h : FurtherTheory.BV.IsChartDensity μ x₀ ρ)
    (hτ : EqOn τ (fun y => ρ y * f ((extChartAt (𝓡 n) x₀).symm y)) (extChartAt (𝓡 n) x₀).target) :
    FurtherTheory.BV.IsChartDensity (scaleDensity f μ) x₀ τ := by
  obtain ⟨hρ, hρ0, h⟩ := h
  set φ := extChartAt (𝓡 n) x₀
  have hT : MeasurableSet φ.target := (isOpen_extChartAt_target x₀).measurableSet
  have hfφ : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
  refine ⟨(hρ.mul hfφ).congr hτ, fun y hy => (mul_pos (hρ0 y hy) (hf0 _)).trans_eq (hτ hy).symm, ?_⟩
  have hm : AEMeasurable φ.symm ((volume.restrict φ.target).withDensity
      fun y => ENNReal.ofReal (ρ y)) :=
    ((continuousOn_extChartAt_symm x₀).aemeasurable hT).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [restrict_withDensity (isOpen_extChartAt_source x₀).measurableSet, h,
    FurtherTheory.Faithful.withDensity_map_of_aemeasurable hm
      hf.continuous.measurable.ennreal_ofReal]
  congr 1
  have h₁ : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) (volume.restrict φ.target) :=
    (hρ.continuousOn.aemeasurable hT).ennreal_ofReal
  have h₂ : AEMeasurable (fun y => ENNReal.ofReal (f (φ.symm y))) (volume.restrict φ.target) :=
    (hfφ.continuousOn.aemeasurable hT).ennreal_ofReal
  refine (withDensity_mul₀ h₁ h₂).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem hT] with y hy
  exact (ENNReal.ofReal_mul (hρ0 y hy).le).symm.trans (congrArg ENNReal.ofReal (hτ hy).symm)

/-- A smooth positive density times a smooth positive function is one. -/
theorem IsSmoothPositiveDensity.withDensity [IsManifold (𝓡 n) ∞ M]
    (hμ : IsSmoothPositiveDensity n μ) : IsSmoothPositiveDensity n (scaleDensity f μ) := fun x₀ =>
  (hμ x₀).elim fun _ h => ⟨_, isChartDensity_scaleDensity hf hf0 h fun _ _ => rfl⟩

omit hf hf0 in
/-- Two smooth positive densities differ by a smooth positive function. -/
theorem exists_eq_scaleDensity [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] {ν : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) (hν : IsSmoothPositiveDensity n ν) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧ scaleDensity f μ = ν := by
  obtain ⟨δ, hδ, hμδ⟩ := exists_isDensitySection hμ
  obtain ⟨ε, hε, hνε⟩ := exists_isDensitySection hν
  let b (x : M) : Fin n → TangentSpace (𝓡 n) x := fun i =>
    (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n))
  have hb (x : M) : LinearIndependent ℝ (b x) := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent
    convert! h using 1
    exact funext fun i => by simp [b]; rfl
  have key (x₀ : M) {p : M} (hp : p ∈ (extChartAt (𝓡 n) x₀).source) : ε p (b p) / δ p (b p) =
      chartCoefficient ε x₀ (extChartAt (𝓡 n) x₀ p) /
        chartCoefficient δ x₀ (extChartAt (𝓡 n) x₀ p) := by
    have h := (hδ.pos p _ (hb p)).ne'
    rw [hδ.apply_eq hp] at h ⊢
    rw [hε.apply_eq hp, mul_div_mul_right _ _ (right_ne_zero_of_mul h)]
  have h0 (x : M) : 0 < ε x (b x) / δ x (b x) := div_pos (hε.pos x _ (hb x)) (hδ.pos x _ (hb x))
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => ε x (b x) / δ x (b x) := fun x₀ => by
    have h := ((hε.contDiffOn x₀).div (hδ.contDiffOn x₀) fun y hy =>
      (hδ.chartCoefficient_pos hy).ne').contMDiffOn.comp (contMDiffOn_extChartAt (x := x₀))
        fun y hy => (extChartAt (𝓡 n) x₀).map_source (by simpa using hy)
    refine (h.contMDiffAt (chart_source_mem_nhds _ x₀)).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x₀] with p hp using key x₀ hp
  refine ⟨_, hf, h0, (existsUnique_isIntegralOf hε).unique ((isIntegralOf_iff hε).2 fun x₀ =>
    isChartDensity_scaleDensity hf h0 ((isIntegralOf_iff hδ).1 hμδ x₀) fun y hy => ?_) hνε⟩
  have h := key x₀ ((extChartAt (𝓡 n) x₀).map_target hy)
  rw [(extChartAt (𝓡 n) x₀).right_inv hy] at h
  exact ((congrArg (chartCoefficient δ x₀ y * ·) h).trans
    (mul_div_cancel₀ _ (hδ.chartCoefficient_pos hy).ne')).symm

/-- The integral over `f μ`. -/
theorem integral_scaleDensity (g : M → ℝ) : ∫ x, g x ∂scaleDensity f μ = ∫ x, f x * g x ∂μ := by
  refine (integral_withDensity_eq_integral_smul (f := fun x => (f x).toNNReal)
    hf.continuous.measurable.real_toNNReal g).trans (integral_congr_ae (.of_forall fun x => ?_))
  simp [NNReal.smul_def, (hf0 x).le]

/-- The first derivative for another density. -/
theorem IsFirstDerivative.scaleDensity {k : ℕ} {F : Functional E (1 + k)}
    {δ : M → Fin E.size → Functional E k} (h : IsFirstDerivative μ F δ) :
    IsFirstDerivative (scaleDensity f μ) F fun x c => (f x)⁻¹ • δ x c where
  isDistribution x c := (h.isDistribution x c).const_smul (inv_ne_zero (hf0 x).ne')
  contMDiff_apply c w hw := (hf.inv₀ fun x => (hf0 x).ne').mul (h.contMDiff_apply c w hw)
  apply_eq s hs := by
    rw [h.apply_eq s hs, integral_scaleDensity hf hf0]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [Finset.mul_sum, (hf0 x).ne']

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] (hμ : IsSmoothPositiveDensity n μ)
include hμ

/-- The chosen first derivatives for two densities differ by the factor between the densities. -/
theorem firstDerivative_scaleDensity {k : ℕ} {F : Functional E (1 + k)}
    (h : ∃ δ, IsFirstDerivative μ F δ) (x : M) (c : Fin E.size) {w : Kernel E k}
    (hw : IsTestKernel w) :
    f x * firstDerivative (scaleDensity f μ) F x c w = firstDerivative μ F x c w := by
  have h₁ : IsFirstDerivative μ F (firstDerivative μ F) := Classical.epsilon_spec h
  have h₂ := h₁.scaleDensity hf hf0
  have h₃ : IsFirstDerivative (scaleDensity f μ) F (firstDerivative (scaleDensity f μ) F) :=
    Classical.epsilon_spec ⟨_, h₂⟩
  rw [h₃.apply_eq_apply (hμ.withDensity hf hf0) h₂ x c hw]
  simp [(hf0 x).ne']

/-- **The antibracket does not depend on the density** with which the pairing is written: if the
density is multiplied by a function, the pairing is divided by it and its inverse multiplied. -/
theorem bracketId_scaleDensity {K : M → Matrix (Fin E.size) (Fin E.size) ℝ} {A : Jet E}
    (hA : HasSmoothFirstDerivative μ A) (B : Jet E) {m : ℕ} {w : Kernel E m}
    (hw : IsTestKernel w) :
    bracketId (scaleDensity f μ) (fun x => f x • K x) A B m w = bracketId μ K A B m w := by
  simp only [bracketId, Pi.neg_apply, Finset.sum_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun p _ => ?_)
  obtain ⟨⟨k, l⟩, hp⟩ := p
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  simp only [castFunctional, castKernel_rfl, crossId]
  refine Finset.sum_congr rfl fun π _ => congrArg _ (funext fun y => funext fun γ =>
    Finset.sum_congr rfl fun c _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm (f _), mul_assoc,
    firstDerivative_scaleDensity hf hf0 hμ (hA k)]
  have h := isTestKernel_firstSlice (isTestKernel_reindex_perm hw π) (y ∘ Fin.natAdd 1)
    (γ ∘ Fin.natAdd 1)
  refine ⟨contMDiff_pi_space.2 fun α => contMDiff_const.mul (contMDiff_pi_space.1 h.1 α),
    h.2.mono fun x hx h0 => hx (funext fun α => ?_)⟩
  have h' : reindex π w (Fin.append x (y ∘ Fin.natAdd 1)) (Fin.append α (γ ∘ Fin.natAdd 1)) = 0 :=
    congrFun h0 α
  show _ * reindex π w _ _ = 0
  rw [h', mul_zero]

omit hμ [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A local functional is one for every density. -/
theorem IsLocalFunctional.scaleDensity {k : ℕ} {F : Functional E (k + 1)}
    (h : IsLocalFunctional μ F) : IsLocalFunctional (scaleDensity f μ) F := by
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := h
  have hφ : ContMDiff (powModel n (k + 1)) 𝓘(ℝ, ℝ) ∞ fun y : Fin (k + 1) → M => (f (y 0))⁻¹ :=
    (hf.comp (contMDiff_pow_apply 0)).inv₀ fun _ => (hf0 _).ne'
  refine ⟨fun s y => (f (y 0))⁻¹ * D s y, ⟨r, ?_⟩, fun s hs => ?_⟩
  · exact hD.pullback LinearMap.id
      ({ toFun := fun g y => (f (y 0))⁻¹ * g y
         map_add' := fun _ _ => funext fun _ => mul_add _ _ _
         map_smul' := fun c s => funext fun _ => mul_left_comm _ _ _ } :
          ((Fin (k + 1) → M) → ℝ) →ₗ[ℝ] ((Fin (k + 1) → M) → ℝ)) id (fun _ hg => hg)
      (fun _ hw => hφ.mul hw) (fun _ hf => hf) (fun f s => rfl) fun _ _ => funext fun _ =>
        mul_left_comm _ _ _
  · rw [hFD s hs, integral_scaleDensity hf hf0]
    exact integral_congr_ae (.of_forall fun x => by simp [(hf0 x).ne'])

omit hμ in
/-- The same fields with the same pairing, written with the density `f μ`. -/
@[simps]
def PairedBundle.scaleDensity (P : PairedBundle n M) : PairedBundle n M where
  bundle := P.bundle
  density := BVTheory.scaleDensity f P.density
  isSmoothPositiveDensity := P.isSmoothPositiveDensity.withDensity hf hf0
  pairing x := (f x)⁻¹ • P.pairing x
  coevaluation x := f x • P.coevaluation x
  contMDiff_pairing a b := (hf.inv₀ fun x => (hf0 x).ne').mul (P.contMDiff_pairing a b)
  contMDiff_coevaluation a b := hf.mul (P.contMDiff_coevaluation a b)
  pairing_eq x := by rw [Matrix.mul_smul, Matrix.smul_mul, P.pairing_eq]
  coevaluation_eq x := by rw [Matrix.mul_smul, Matrix.smul_mul, P.coevaluation_eq]
  pairing_eq_zero x a b h := by simp [P.pairing_eq_zero x a b h]
  pairing_swap x a b := by simp [P.pairing_swap x a b, mul_left_comm]
  coevaluation_pairing x a c := by
    rw [← P.coevaluation_pairing x a c]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := (hf0 x).ne'
    simp only [Matrix.smul_apply, smul_eq_mul]
    field_simp

omit hμ [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The pairing of two fields is the same. -/
theorem pairingIntegral_scaleDensity (om : M → Matrix (Fin E.size) (Fin E.size) ℝ)
    (u v : M → Fin E.size → ℝ) :
    pairingIntegral (scaleDensity f μ) (fun x => (f x)⁻¹ • om x) u v =
      pairingIntegral μ om u v := by
  refine (integral_scaleDensity hf hf0 _).trans (integral_congr_ae (.of_forall fun x => ?_))
  have h := (hf0 x).ne'
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp

omit hμ in
/-- **The density is a choice of notation**: the same classical theory, written with the density
`f μ`. -/
@[simps toPairedBundle differential interaction]
def ClassicalTheory.scaleDensity (T : ClassicalTheory n M) : ClassicalTheory n M where
  toPairedBundle := T.toPairedBundle.scaleDensity hf hf0
  differential := T.differential
  isEllipticComplex := T.isEllipticComplex
  pairing_differential p u v hu huc hv hvc h :=
    (pairingIntegral_scaleDensity hf hf0 _ _ _).trans
      ((T.pairing_differential p u v hu huc hv hvc h).trans
        (congrArg (fun r => -((-1 : ℝ) ^ p * r)) (pairingIntegral_scaleDensity hf hf0 _ _ _).symm))
  interaction := T.interaction
  interaction_eq_zero := T.interaction_eq_zero
  isDistribution_interaction := T.isDistribution_interaction
  isSymmetric_interaction := T.isSymmetric_interaction
  isOfDegree_interaction := T.isOfDegree_interaction
  isLocalFunctional_interaction k := by
    cases k with
    | zero =>
      rw [T.interaction_eq_zero 0 (by norm_num)]
      exact ⟨0, ⟨0, fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
        fun c _ _ => (smul_zero c).symm, fun fs _ _ u _ =>
          congrFun (iteratedCommutator_zero_op fs) u⟩, fun _ _ => (integral_zero _ _).symm⟩
    | succ k => exact (T.isLocalFunctional_interaction (k + 1)).scaleDensity hf hf0
  master_equation m w hw := by
    have h : HasSmoothFirstDerivative T.density T.interaction := fun k =>
      (T.isLocalFunctional_interaction (1 + k)).exists_isFirstDerivative T.isSmoothPositiveDensity
        (T.isDistribution_interaction _)
    rw [← T.master_equation m w hw]
    exact congrArg (fun b => _ + (1 / 2 : ℝ) * b)
      (bracketId_scaleDensity hf hf0 T.isSmoothPositiveDensity h _ hw)

omit hμ in
/-- Its observables have the same differential. -/
theorem ClassicalTheory.isObservableDifferential_scaleDensity_iff {T : ClassicalTheory n M}
    {O O' : Jet T.bundle} :
    (T.scaleDensity hf hf0).IsObservableDifferential O O' ↔ T.IsObservableDifferential O O' := by
  have h : HasSmoothFirstDerivative T.density T.interaction := fun k =>
    (T.isLocalFunctional_interaction (1 + k)).exists_isFirstDerivative T.isSmoothPositiveDensity
      (T.isDistribution_interaction _)
  exact forall_congr' fun m => forall_congr' fun w => forall_congr' fun hw =>
    Eq.congr_right (congrArg (fun b => _ + b)
      (bracketId_scaleDensity hf hf0 T.isSmoothPositiveDensity h _ hw))

omit hf hf0 hμ in
/-- Every smooth positive density can be taken. -/
theorem ClassicalTheory.exists_scaleDensity_density_eq [SecondCountableTopology M]
    (T : ClassicalTheory n M) (hμ : IsSmoothPositiveDensity n μ) :
    ∃ (f : M → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, 0 < f x),
      (T.scaleDensity hf hf0).density = μ := by
  obtain ⟨f, hf, hf0, h⟩ := exists_eq_scaleDensity T.isSmoothPositiveDensity hμ
  exact ⟨f, hf, hf0, h⟩

end BVTheory
