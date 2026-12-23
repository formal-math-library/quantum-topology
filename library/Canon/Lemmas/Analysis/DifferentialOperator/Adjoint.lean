/-
The formal adjoint of a differential operator in coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Instances.RealVectorSpace
import Canon.Lemmas.Analysis.EllipticTorus.Symbol
import Canon.Lemmas.Analysis.DifferentialOperator.IntegrationByParts

/-!
# The formal adjoint in coordinates

On an open `U ⊆ ι → ℝ` an operator `L u = ∑ α, a α (∂ᵅ u)` of order at most `m` has a formal
adjoint for the pairings `∫ ρ ⟪H v, w⟫` given by a density `ρ` without zeros and invertible fibre
forms.  It is an operator of the same shape whose coefficients of degree `m` are
`(-1)ᵐ (H_V†)⁻¹ (a α)† H_W†`, so it is elliptic if `L` is and the two fibres have equal dimension.

## Main results

* `DifferentialOperator.exists_formalAdjoint`: existence, with the leading coefficients.
* `DifferentialOperator.eqOn_of_integral_pairing_eq`: uniqueness.
* `DifferentialOperator.isEllipticSymbol_adjoint`: the adjoint of an elliptic symbol.
-/

open Set MeasureTheory EllipticTorus
open scoped ContDiff InnerProductSpace

noncomputable section

namespace DifferentialOperator

variable {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 W] [CompleteSpace W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]

/-- The composition of two smooth families of complex linear maps is smooth over the reals. -/
theorem contDiffOn_comp_real {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace 𝕜 Y] [IsScalarTower ℝ 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace 𝕜 Z] [IsScalarTower ℝ 𝕜 Z] {s : Set E} {A : E → Y →L[𝕜] Z}
    {B : E → X →L[𝕜] Y} (hA : ContDiffOn ℝ ∞ A s) (hB : ContDiffOn ℝ ∞ B s) :
    ContDiffOn ℝ ∞ (fun x => A x ∘L B x) s :=
  have h : IsBoundedBilinearMap 𝕜 fun p : (Y →L[𝕜] Z) × (X →L[𝕜] Y) => p.1 ∘L p.2 :=
    isBoundedBilinearMap_comp
  (h.contDiff.restrict_scalars ℝ).comp_contDiffOn (hA.prodMk hB)

/-- The adjoint of a smooth family of linear maps is smooth. -/
theorem contDiffOn_adjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → V →L[𝕜] W} (hA : ContDiffOn ℝ ∞ A s) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.adjoint (A x)) s :=
  (((ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := V) (F := W)).toLinearEquiv.toAddMonoidHom
    ).toRealLinearMap (ContinuousLinearMap.adjoint).continuous).contDiff.comp_contDiffOn hA

omit [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- The adjoint of an invertible linear map is invertible. -/
theorem isUnit_adjoint {H : V →L[𝕜] V} (h : IsUnit H) : IsUnit (ContinuousLinearMap.adjoint H) := by
  simpa only [ContinuousLinearMap.star_eq_adjoint] using h.star

/-- The inverse of a smooth family of invertible linear maps is smooth. -/
theorem contDiffOn_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A : E → V →L[𝕜] V} (hA : ContDiffOn ℝ ∞ A s) (h0 : ∀ x ∈ s, IsUnit (A x)) :
    ContDiffOn ℝ ∞ (fun x => Ring.inverse (A x)) s := fun x hx => by
  obtain ⟨u, hu⟩ := h0 x hx
  exact ((hu ▸ contDiffAt_ringInverse 𝕜 u).restrict_scalars ℝ).comp_contDiffWithinAt x (hA x hx)

/-- An invertible linear map is injective at zero. -/
theorem eq_zero_of_isUnit {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsUnit T) {y : X} (hy : T y = 0) : y = 0 := by
  obtain ⟨u, rfl⟩ := hT
  have h : (↑u⁻¹ : X →L[𝕜] X) ((u : X →L[𝕜] X) y) = y := DFunLike.congr_fun u.inv_mul y
  rw [hy, map_zero] at h
  exact h.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set (ι → ℝ)}

/-- An operator with coefficients smooth on `U` takes smooth maps to smooth maps. -/
theorem contDiffOn_sum_multiPartial {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [IsScalarTower ℝ 𝕜 G] (hU : IsOpen U) (S : Finset (ι → ℕ))
    {b : (ι → ℕ) → (ι → ℝ) → F →L[𝕜] G} (hb : ∀ α ∈ S, ContDiffOn ℝ ∞ (b α) U)
    {f : (ι → ℝ) → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => ∑ α ∈ S, b α x (multiPartial α f x)) U :=
  ContDiffOn.sum fun α hα =>
    contDiffOn_clm_apply_real (hb α hα) (contDiffOn_multiPartial hU hf α)

/-- The formal adjoint of an operator in coordinates exists and is an operator of order at most
`m`, with the adjoint leading coefficients. -/
theorem exists_formalAdjoint (hU : IsOpen U) {m : ℕ} (S : Finset (ι → ℕ))
    (hS : ∀ α ∈ S, degree α ≤ m) {a : (ι → ℕ) → (ι → ℝ) → V →L[𝕜] W}
    (ha : ∀ α ∈ S, ContDiffOn ℝ ∞ (a α) U) {ρ : (ι → ℝ) → ℝ} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρ0 : ∀ x ∈ U, ρ x ≠ 0) {HV : (ι → ℝ) → V →L[𝕜] V} (hHV : ContDiffOn ℝ ∞ HV U)
    (hHV0 : ∀ x ∈ U, IsUnit (HV x)) {HW : (ι → ℝ) → W →L[𝕜] W}
    (hHW : ContDiffOn ℝ ∞ HW U) :
    ∃ (T : Finset (ι → ℕ)) (b : (ι → ℕ) → (ι → ℝ) → W →L[𝕜] V),
      (∀ γ, ContDiffOn ℝ ∞ (b γ) U) ∧ (∀ γ ∈ T, degree γ ≤ m) ∧
      T.filter (fun γ => degree γ = m) = S.filter (fun γ => degree γ = m) ∧
      (∀ γ ∈ S, degree γ = m → EqOn (b γ) (fun x => (-1 : 𝕜) ^ m •
        (Ring.inverse (ContinuousLinearMap.adjoint (HV x)) ∘L
          ContinuousLinearMap.adjoint (a γ x) ∘L ContinuousLinearMap.adjoint (HW x))) U) ∧
      ∀ u : (ι → ℝ) → V, ∀ w : (ι → ℝ) → W, ContDiff ℝ ∞ u → HasCompactSupport u →
        tsupport u ⊆ U → ContDiffOn ℝ ∞ w U →
        ∫ x, ρ x • ⟪HW x (∑ α ∈ S, a α x (multiPartial α u x)), w x⟫_𝕜 =
          ∫ x, ρ x • ⟪HV x (u x), ∑ γ ∈ T, b γ x (multiPartial γ w x)⟫_𝕜 := by
  classical
  set B : (ι → ℕ) → (ι → ℝ) → W →L[𝕜] V := fun α x =>
    if α ∈ S then ρ x • (ContinuousLinearMap.adjoint (a α x) ∘L
      ContinuousLinearMap.adjoint (HW x)) else 0 with hBdef
  have hB : ∀ α, ContDiffOn ℝ ∞ (B α) U := fun α => by
    by_cases hα : α ∈ S
    · simp only [hBdef, if_pos hα]
      exact hρ.smul (contDiffOn_comp_real (contDiffOn_adjoint (ha α hα)) (contDiffOn_adjoint hHW))
    · simp only [hBdef, if_neg hα]
      exact contDiffOn_const
  choose c hc hcα hexp using fun α => exists_multiPartial_clm_apply hU α (hB α)
  set J : (ι → ℝ) → V →L[𝕜] V := fun x => Ring.inverse (ContinuousLinearMap.adjoint (HV x))
  have hJ : ContDiffOn ℝ ∞ J U :=
    contDiffOn_inverse (contDiffOn_adjoint hHV) fun x hx => isUnit_adjoint (hHV0 x hx)
  set Q : (ι → ℕ) → (ι → ℝ) → W →L[𝕜] V := fun γ x =>
    ∑ α ∈ S, if γ ≤ α then (-1 : 𝕜) ^ degree α • c α γ x else 0
  refine ⟨S.biUnion Finset.Iic, fun γ x => (ρ x)⁻¹ • (J x ∘L Q γ x), fun γ => ?_, ?_, ?_, ?_, ?_⟩
  · refine (hρ.inv hρ0).smul (contDiffOn_comp_real hJ (ContDiffOn.sum fun α _ => ?_))
    split_ifs
    exacts [(hc α γ).const_smul _, contDiffOn_const]
  · simp only [Finset.mem_biUnion, Finset.mem_Iic]
    exact fun γ ⟨α, hα, hle⟩ => (Finset.sum_le_sum fun i _ => hle i).trans (hS α hα)
  all_goals
    have htop : ∀ α ∈ S, ∀ γ, γ ≤ α → degree γ = m → γ = α := fun α hα γ hle hγ => funext
      fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1
        (le_antisymm (Finset.sum_le_sum fun i _ => hle i) ((hS α hα).trans_eq hγ.symm)) i
          (Finset.mem_univ i)
  · ext γ
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Iic]
    exact ⟨fun ⟨⟨α, hα, hle⟩, hγ⟩ => ⟨htop α hα γ hle hγ ▸ hα, hγ⟩,
      fun ⟨hγS, hγ⟩ => ⟨⟨γ, hγS, le_rfl⟩, hγ⟩⟩
  · intro γ hγS hγ x hx
    have hQ : Q γ x = (-1 : 𝕜) ^ m • B γ x := by
      simp only [Q]
      rw [Finset.sum_eq_single_of_mem γ hγS fun α hα hne => if_neg fun hle =>
        hne (htop α hα γ hle hγ).symm, if_pos le_rfl, hγ, hcα]
    simp only [hQ, hBdef, if_pos hγS, J]
    rw [smul_comm ((-1 : 𝕜) ^ m) (ρ x), ContinuousLinearMap.comp_smul, smul_smul,
      inv_mul_cancel₀ (hρ0 x hx), one_smul, ContinuousLinearMap.comp_smul]
  · intro u w hu hus huU hw
    set g : (ι → ℕ) → (ι → ℝ) → V := fun α x => B α x (w x) with hgdef
    have hg : ∀ α, ContDiffOn ℝ ∞ (g α) U := fun α => contDiffOn_clm_apply_real (hB α) hw
    have hl : ∀ x, ρ x • ⟪HW x (∑ α ∈ S, a α x (multiPartial α u x)), w x⟫_𝕜 =
        ∑ α ∈ S, ⟪multiPartial α u x, g α x⟫_𝕜 := fun x => by
      simp only [map_sum, sum_inner, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      simp only [hgdef, hBdef, if_pos hα, smul_apply]
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (ρ x) ((ContinuousLinearMap.adjoint (a α x) ∘L
          ContinuousLinearMap.adjoint (HW x)) (w x)), inner_smul_right, RCLike.real_smul_eq_coe_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
    have hr : ∀ x, ρ x • ⟪HV x (u x), ∑ γ ∈ S.biUnion Finset.Iic,
        ((ρ x)⁻¹ • (J x ∘L Q γ x)) (multiPartial γ w x)⟫_𝕜 =
        ∑ α ∈ S, (-1 : 𝕜) ^ degree α * ⟪u x, multiPartial α (g α) x⟫_𝕜 := fun x => by
      by_cases hx : x ∈ U
      swap
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (huU h)]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, inner_sum,
        RCLike.real_smul_eq_coe_smul (K := 𝕜) (ρ x)⁻¹, inner_smul_right, Finset.smul_sum, RCLike.real_smul_eq_coe_mul]
      rw [Finset.sum_congr rfl fun α (hα : α ∈ S) => congrArg
        (fun z => (-1 : 𝕜) ^ degree α * ⟪u x, z⟫_𝕜) (hexp α w hw hx)]
      have hQ : ∀ γ, (ρ x : 𝕜) * (((ρ x)⁻¹ : ℝ) * ⟪HV x (u x), J x (Q γ x
          (multiPartial γ w x))⟫_𝕜) = ⟪u x, Q γ x (multiPartial γ w x)⟫_𝕜 := fun γ => by
        obtain ⟨z, hz⟩ := isUnit_adjoint (hHV0 x hx)
        rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ (hρ0 x hx), RCLike.ofReal_one,
          one_mul, ← ContinuousLinearMap.adjoint_inner_right]
        simp only [J, ← hz, Ring.inverse_unit]
        exact congrArg _ (DFunLike.congr_fun z.mul_inv _)
      rw [Finset.sum_congr rfl fun γ _ => hQ γ]
      simp only [Q, sum_apply, inner_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem Finset.Iic hα)
        fun γ _ hγ => by simp [if_neg (fun h => hγ (Finset.mem_Iic.2 h))]]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      rw [if_pos (Finset.mem_Iic.1 hγ), smul_apply, inner_smul_right]
    simp only [hl, hr]
    rw [integral_finsetSum, integral_finsetSum]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_inner_multiPartial hU α hu hus huU (hg α), integral_const_mul]
      rfl
    · exact fun α _ => (integrable_inner_test hU hu hus huU
        (contDiffOn_multiPartial hU (hg α) α)).const_mul _
    · exact fun α _ => integrable_inner_test hU (test_multiPartial α hu hus).1
        (test_multiPartial α hu hus).2.1 ((test_multiPartial α hu hus).2.2.trans huU) (hg α)

omit [DecidableEq ι] in
/-- The pairing against test maps determines a map continuous on `U`, so formal adjoints are
unique. -/
theorem eqOn_of_integral_pairing_eq (hU : IsOpen U) {ρ : (ι → ℝ) → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ0 : ∀ x ∈ U, ρ x ≠ 0) {HV : (ι → ℝ) → V →L[𝕜] V}
    (hHV : ContDiffOn ℝ ∞ HV U) (hHV0 : ∀ x ∈ U, IsUnit (HV x)) {f g : (ι → ℝ) → V}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (h : ∀ u : (ι → ℝ) → V, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ U →
      ∫ x, ρ x • ⟪HV x (u x), f x⟫_𝕜 = ∫ x, ρ x • ⟪HV x (u x), g x⟫_𝕜) :
    EqOn f g U := by
  set k : (ι → ℝ) → V := fun x => ρ x • ContinuousLinearMap.adjoint (HV x) (f x - g x) with hk
  have hk' : ContDiffOn ℝ ∞ k U :=
    hρ.smul (contDiffOn_clm_apply_real (contDiffOn_adjoint hHV) (hf.sub hg))
  have h0 : EqOn k 0 U := eqOn_zero_of_integral_inner_eq_zero hU hk'.continuousOn
    fun u hu hus huU => by
      have key : ∀ q : (ι → ℝ) → V, ∀ x, ρ x • ⟪HV x (u x), q x⟫_𝕜 =
          ⟪u x, ρ x • ContinuousLinearMap.adjoint (HV x) (q x)⟫_𝕜 := fun q x => by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (ρ x) (ContinuousLinearMap.adjoint (HV x) (q x)), inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right, RCLike.real_smul_eq_coe_mul]
      have hint : ∀ q : (ι → ℝ) → V, ContDiffOn ℝ ∞ q U →
          Integrable fun x => ⟪u x, ρ x • ContinuousLinearMap.adjoint (HV x) (q x)⟫_𝕜 :=
        fun q hq => integrable_inner_test hU hu hus huU
          (hρ.smul (contDiffOn_clm_apply_real (contDiffOn_adjoint hHV) hq))
      have h' := h u hu hus huU
      simp only [key] at h'
      simp only [hk, map_sub, smul_sub, inner_sub_right]
      rw [integral_sub (hint f hf) (hint g hg), h', sub_self]
  intro x hx
  have h1 : ContinuousLinearMap.adjoint (HV x) (f x - g x) = 0 :=
    (smul_eq_zero.1 (show k x = 0 from h0 hx)).resolve_left (hρ0 x hx)
  exact sub_eq_zero.1 (eq_zero_of_isUnit (isUnit_adjoint (hHV0 x hx)) h1)

/-- The adjoint symbol of an elliptic symbol between fibres of equal dimension is elliptic. -/
theorem isEllipticSymbol_adjoint {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {ι : Type*} [Fintype ι] {top : Finset (ι → ℕ)}
    {A : (ι → ℕ) → V →L[ℂ] W} (hA : IsEllipticSymbol top A)
    (hdim : Module.finrank ℂ V = Module.finrank ℂ W) {K : V →L[ℂ] V} (hK : IsUnit K)
    {H : W →L[ℂ] W} (hH : IsUnit H) {c : ℂ} (hc : c ≠ 0) :
    IsEllipticSymbol top fun α => c • (K ∘L ContinuousLinearMap.adjoint (A α) ∘L H) := by
  intro ξ hξ w hw
  set σ : V →L[ℂ] W := ∑ α ∈ top, (realMonomial α ξ : ℂ) • A α
  have hσ : Function.Injective σ := (injective_iff_map_eq_zero σ).2 fun v hv =>
    hA ξ hξ v (by simpa [σ, sum_apply] using hv)
  have hsurj : Function.Surjective σ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := σ.toLinearMap)).1 hσ
  have heq : ∑ α ∈ top, (realMonomial α ξ : ℂ) • (c • (K ∘L ContinuousLinearMap.adjoint (A α)
      ∘L H)) w = c • K (ContinuousLinearMap.adjoint σ (H w)) := by
    simp only [σ, map_sum, map_smulₛₗ, Complex.conj_ofReal, sum_apply, Finset.smul_sum,
      smul_apply]
    exact Finset.sum_congr rfl fun α _ => smul_comm _ _ _
  rw [heq, smul_eq_zero, or_iff_right hc] at hw
  have h0 := eq_zero_of_isUnit hK hw
  refine eq_zero_of_isUnit hH (ext_inner_left ℂ fun z => ?_)
  obtain ⟨v, rfl⟩ := hsurj z
  rw [← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right, inner_zero_right]

end DifferentialOperator
