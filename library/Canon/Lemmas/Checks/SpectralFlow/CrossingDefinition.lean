/-
The spectral flow of a differentiable path is the sum of the signatures of its crossing operators.
-/
import Canon.Lemmas.Checks.SpectralFlow.Generic
import Canon.Lemmas.Checks.SpectralFlow.Sum
import Canon.Lemmas.Checks.SpectralFlow.Underlying

/-!
# The definition of the spectral flow by crossing operators

Let `T t`, for `a ≤ t ≤ b`, be self-adjoint operators in a real or complex Hilbert space with one
domain `X`, compactly included by `j`, differentiable in `t` for the norm of operators from `X`.
For small positive `ε` the operators `T a + ε` and `T b + ε` are invertible; for almost every `ε`
the path `T + ε` is transversal, that is, its crossing operators are invertible; and for each `ε`
with both properties the signatures of the crossing operators of `T + ε` add up to the spectral flow
of `SpectralFlow.IsSpectralFlow`, which counts by partitions of the interval.

## Main definitions and results

* `Checks.CrossingSum.IsTransversal`: transversal paths.
* `Checks.CrossingSum.exists_forall_bijective`, `Checks.CrossingSum.ae_isTransversal`: such `ε`
  exist.
* `Checks.CrossingSum.isSpectralFlow_iff_eq_finsum_signature`: the sum is the spectral flow.
-/

open Module Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow SpectralFlow.CompactResolvent

variable {𝕜 : Type*} [RCLike 𝕜] {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗] [CompleteSpace 𝓗]

/-- A path of operators `T t` with derivative `T' t` is **transversal** over `[a, b]` if its
crossing operators, endomorphisms of spaces of finite dimension, have no kernel. -/
def IsTransversal (j : X →L[𝕜] 𝓗) (T T' : ℝ → X →L[𝕜] 𝓗) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, eigenspace (crossingOperator j (T t) (T' t)) 0 = ⊥

section Real

variable [CompleteSpace X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [InnerProductSpace ℝ 𝓗]
  [IsScalarTower ℝ 𝕜 𝓗] {j S : X →L[𝕜] 𝓗}

omit [CompleteSpace 𝓗] [CompleteSpace X] in
/-- The real operator underlying an unbounded operator has the same eigenvectors. -/
theorem eigenspace_toPMap_restrictScalars (hj : Function.Injective j) (μ : ℝ) :
    eigenspace (toPMap (j.restrictScalars ℝ) (S.restrictScalars ℝ)) μ =
      (eigenspace (ofDomain j S) μ).restrictScalars ℝ := by
  rw [CompactResolvent.eigenspace_toPMap (j := j.restrictScalars ℝ) hj, ofDomain,
    eigenspace_ofPair hj]
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.restrictScalars_mem,
    LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_restrictScalars']
  simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- A self-adjoint operator with compactly included domain has compact resolvent. -/
theorem compactResolvent_restrictScalars (hre : ∀ x y : 𝓗, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜)
    (hc : IsCompactOperator j) (hj : Function.Injective j) (hS : IsSelfAdjoint (ofDomain j S)) :
    CompactResolvent (j.restrictScalars ℝ) (S.restrictScalars ℝ) := by
  refine CompactResolvent.of_maximal hc hj (fun v w => ?_) fun x y h => ?_
  · rw [hre, hre]
    exact congrArg _ (inner_apply_eq_of_isSelfAdjoint hj hS v w)
  · refine exists_apply_eq_of_isSelfAdjoint hj hS fun v => ?_
    have h1 : ∀ w, RCLike.re ⟪x, S w⟫_𝕜 = RCLike.re ⟪y, j w⟫_𝕜 := fun w => by
      rw [← hre, ← hre]
      exact h w
    refine RCLike.ext (h1 v) ?_
    have h2 := h1 ((RCLike.I : 𝕜) • v)
    rw [map_smul, map_smul, inner_smul_right, inner_smul_right, RCLike.I_mul_re,
      RCLike.I_mul_re] at h2
    exact neg_inj.1 h2

/-- The kernel of an operator with compact resolvent has finite dimension. -/
theorem finiteDimensional_ker (h : CompactResolvent (j.restrictScalars ℝ) (S.restrictScalars ℝ)) :
    FiniteDimensional 𝕜 (LinearMap.ker (S : X →ₗ[𝕜] 𝓗)) := by
  have h1 := h.finiteDimensional_map_ker
  have h2 : FiniteDimensional ℝ (LinearMap.ker (S.restrictScalars ℝ : X →ₗ[ℝ] 𝓗)) :=
    (Submodule.equivMapOfInjective _ h.injective
      (LinearMap.ker (S.restrictScalars ℝ : X →ₗ[ℝ] 𝓗))).symm.finiteDimensional
  have h3 : Module.Finite ℝ (LinearMap.ker (S : X →ₗ[𝕜] 𝓗)) := h2
  exact Module.Finite.of_restrictScalars_finite ℝ 𝕜 _

/-- An invertible crossing operator splits the kernel, and the dimensions of the two parts are the
numbers of its positive and of its negative eigenvalues. -/
theorem exists_splits (hre : ∀ x y : 𝓗, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜)
    (h : CompactResolvent (j.restrictScalars ℝ) (S.restrictScalars ℝ)) {B : X →L[𝕜] 𝓗}
    (hB : ∀ v w, ⟪B v, j w⟫_𝕜 = ⟪j v, B w⟫_𝕜)
    (htr : eigenspace (crossingOperator j S B) 0 = ⊥) :
    ∃ P N : Submodule ℝ X,
      Splits (j.restrictScalars ℝ) (S.restrictScalars ℝ) (B.restrictScalars ℝ) P N ∧
      finrank ℝ P = finrank ℝ 𝕜 * eigenCount (crossingOperator j S B) (Ioi 0) ∧
      finrank ℝ N = finrank ℝ 𝕜 * eigenCount (crossingOperator j S B) (Iio 0) := by
  have hj : Function.Injective j := h.injective
  have := finiteDimensional_ker h
  obtain ⟨P, N, hP, hN, hP', hN', hsum, m, hm, h1, h2⟩ :=
    exists_split hj (fun v w _ _ => hB v w) htr
  have hfr : ∀ Q : Submodule 𝕜 X, finrank ℝ (Q.restrictScalars ℝ) = finrank ℝ 𝕜 * finrank 𝕜 Q :=
    fun Q => (Module.finrank_mul_finrank ℝ 𝕜 Q).symm
  have hcount : eigenCount (toPMap (j.restrictScalars ℝ) (S.restrictScalars ℝ)) {0} =
      finrank ℝ 𝕜 * finrank 𝕜 (LinearMap.ker (S : X →ₗ[𝕜] 𝓗)) := by
    rw [eigenCount_eq_mul (eigenspace_toPMap_restrictScalars hj)]
    have h3 : spectralSubspace (ofDomain j S) {0} = (LinearMap.ker (S : X →ₗ[𝕜] 𝓗)).map
        (j : X →ₗ[𝕜] 𝓗) := by
      rw [← Icc_self, spectralSubspace_Icc_self, ofDomain, eigenspace_ofPair hj]
      simp
    unfold eigenCount
    rw [h3]
    exact congrArg _ (Submodule.equivMapOfInjective _ hj _).finrank_eq.symm
  refine ⟨P.restrictScalars ℝ, N.restrictScalars ℝ, ⟨hP, hN, ⟨m, hm, fun v hv => ?_,
    fun v hv => ?_⟩, ?_⟩, (hfr P).trans (congrArg _ hP'), (hfr N).trans (congrArg _ hN')⟩
  · exact (h1 v hv).trans_eq (hre _ _).symm
  · exact (h2 v hv).trans_eq (congrArg _ (hre _ _).symm)
  · rw [hcount, hsum, mul_add, hfr, hfr]

variable {T T' : ℝ → X →L[𝕜] 𝓗} {a b : ℝ}

omit [CompleteSpace 𝓗] [CompleteSpace X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
/-- The derivative of a path of symmetric operators is symmetric. -/
theorem inner_deriv_eq (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b)
    (hT : HasDerivWithinAt T (T' t) (Icc a b) t)
    (hs : ∀ t ∈ Icc a b, ∀ v w, ⟪T t v, j w⟫_𝕜 = ⟪j v, T t w⟫_𝕜) (v w : X) :
    ⟪T' t v, j w⟫_𝕜 = ⟪j v, T' t w⟫_𝕜 := by
  have hne : (𝓝[Icc a b \ {t}] t).NeBot := by
    rw [← accPt_principal_iff_nhdsWithin]
    exact (uniqueDiffOn_Icc hab t ht).accPt
  have hlim := hasDerivWithinAt_iff_tendsto_slope.1 hT
  have hv : ∀ u, Tendsto (fun s => slope T t s u) (𝓝[Icc a b \ {t}] t) (𝓝 (T' t u)) := fun u =>
    (ContinuousLinearMap.apply 𝕜 𝓗 u).continuous.continuousAt.tendsto.comp hlim
  refine tendsto_nhds_unique ((hv v).inner (𝕜 := 𝕜) tendsto_const_nhds)
    ((tendsto_const_nhds.inner (𝕜 := 𝕜) (hv w)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hsm : ∀ u, slope T t s u = (((s - t)⁻¹ : ℝ) : 𝕜) • (T s u - T t u) := fun u => by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rfl
  rw [hsm, hsm, inner_smul_right, inner_smul_left, RCLike.conj_ofReal, inner_sub_left,
    inner_sub_right, hs s hs'.1, hs t ht]

omit [CompleteSpace 𝓗] [CompleteSpace X] in
/-- The path of underlying real operators is differentiable. -/
theorem hasDerivWithinAt_restrictScalars {t : ℝ} (hT : HasDerivWithinAt T (T' t) (Icc a b) t) :
    HasDerivWithinAt (fun s => (T s).restrictScalars ℝ) ((T' t).restrictScalars ℝ) (Icc a b) t :=
  (ContinuousLinearMap.restrictScalarsL 𝕜 X 𝓗 ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hT

/-- The spectral flow as a sum, with the real structures as data. -/
theorem isSpectralFlow_finsum_signature (hre : ∀ x y : 𝓗, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜)
    (hc : IsCompactOperator j) (hj : Function.Injective j) (hab : a < b)
    (hT : ∀ t ∈ Icc a b, HasDerivWithinAt T (T' t) (Icc a b) t)
    (hsa : ∀ t ∈ Icc a b, IsSelfAdjoint (ofDomain j (T t))) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ δ ∈ Ioc 0 ε, Function.Injective (T a + δ • j))
    (hb : ∀ δ ∈ Ioc 0 ε, Function.Injective (T b + δ • j))
    (htr : IsTransversal j (fun t => T t + ε • j) T' a b) :
    {t | t ∈ Icc a b ∧ ¬ Function.Injective (T t + ε • j)}.Finite ∧
      IsSpectralFlow (fun t => ofDomain j (T t)) a b
        (∑ᶠ t ∈ Ioo a b, signature (crossingOperator j (T t + ε • j) (T' t))) := by
  have hreg : ∀ t ∈ Icc a b, CompactResolvent (j.restrictScalars ℝ) ((T t).restrictScalars ℝ) :=
    fun t ht => compactResolvent_restrictScalars hre hc hj (hsa t ht)
  have hregε : ∀ t ∈ Icc a b,
      CompactResolvent (j.restrictScalars ℝ) ((T t + ε • j).restrictScalars ℝ) := fun t ht =>
    add_smul (hreg t ht) ε
  have hsymm : ∀ t ∈ Icc a b, ∀ v w, ⟪T' t v, j w⟫_𝕜 = ⟪j v, T' t w⟫_𝕜 := fun t ht =>
    inner_deriv_eq hab ht (hT t ht) fun s hs => inner_apply_eq_of_isSelfAdjoint hj (hsa s hs)
  have hT' : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => T s + ε • j) (T' t) (Icc a b) t :=
    fun t ht => (hT t ht).add_const _
  have hsplit : ∀ t : ℝ, ∃ P N : Submodule ℝ X, t ∈ Icc a b →
      Splits (j.restrictScalars ℝ) ((T t + ε • j).restrictScalars ℝ) ((T' t).restrictScalars ℝ)
        P N ∧
      finrank ℝ P = finrank ℝ 𝕜 * eigenCount (crossingOperator j (T t + ε • j) (T' t)) (Ioi 0) ∧
      finrank ℝ N = finrank ℝ 𝕜 * eigenCount (crossingOperator j (T t + ε • j) (T' t)) (Iio 0) :=
    fun t => by
      by_cases ht : t ∈ Icc a b
      · obtain ⟨P, N, h⟩ := exists_splits hre (hregε t ht) (hsymm t ht) (htr t ht)
        exact ⟨P, N, fun _ => h⟩
      · exact ⟨⊥, ⊥, fun h => absurd h ht⟩
  choose P N hPN using hsplit
  obtain ⟨hfin, hflow⟩ := isSpectralFlow_sum_crossings (P := P) (N := N) hab.le
    (fun t ht => hasDerivWithinAt_restrictScalars (hT' t ht)) hregε (ha ε ⟨hε, le_rfl⟩)
    (hb ε ⟨hε, le_rfl⟩) fun t ht => (hPN t ht).1
  have hflow' := isSpectralFlow_of_add_smul hab.le
    (fun t ht => (hasDerivWithinAt_restrictScalars (hT t ht)).continuousWithinAt) hreg hε ha hb
    hflow
  refine ⟨hfin, (isSpectralFlow_iff_of_eigenspace_eq fun t μ =>
    eigenspace_toPMap_restrictScalars hj μ).1 ?_⟩
  convert hflow' using 1
  rw [← smul_eq_mul, smul_finsum]
  refine finsum_congr fun t => ?_
  rw [smul_finsum]
  refine finsum_congr fun ht => ?_
  obtain ⟨-, h1, h2⟩ := hPN t (Ioo_subset_Icc_self ht)
  rw [h1, h2, signature, smul_eq_mul, mul_sub, Nat.cast_mul, Nat.cast_mul]

/-- Almost every shift of the path is transversal, with the real structures as data. -/
theorem ae_isTransversal_aux (hre : ∀ x y : 𝓗, ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_𝕜)
    (hc : IsCompactOperator j) (hj : Function.Injective j)
    (hT : ∀ t ∈ Icc a b, HasDerivWithinAt T (T' t) (Icc a b) t)
    (hsa : ∀ t ∈ Icc a b, IsSelfAdjoint (ofDomain j (T t))) :
    ∀ᵐ ε : ℝ, IsTransversal j (fun t => T t + ε • j) T' a b := by
  have hreg : ∀ t ∈ Icc a b, CompactResolvent (j.restrictScalars ℝ) ((T t).restrictScalars ℝ) :=
    fun t ht => compactResolvent_restrictScalars hre hc hj (hsa t ht)
  have hae := ae_transversal (fun t ht => hasDerivWithinAt_restrictScalars (hT t ht)) hreg
  filter_upwards [(quasiMeasurePreserving_neg (volume : Measure ℝ)).ae hae] with ε hε t ht
  have h0 : CompactResolvent (j.restrictScalars ℝ) ((T t + ε • j).restrictScalars ℝ) :=
    add_smul (hreg t ht) ε
  have hker : ∀ v, (T t + ε • j) v = 0 ↔ T t v = (-ε) • j v := fun v => by
    rw [neg_smul, ← add_eq_zero_iff_eq_neg]
    rfl
  change eigenspace (crossingOperator j (T t + ε • j) (T' t)) 0 = ⊥
  generalize T t + ε • j = A at h0 hker ⊢
  have := finiteDimensional_ker h0
  have : FiniteDimensional 𝕜 (kernel j A) := Module.Finite.map _ _
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨hxd, hx0⟩ := mem_eigenspace_iff_ofReal.1 hx
  obtain ⟨⟨v, hv⟩, rfl⟩ := (mem_domain_ofPair (f := (j : X →ₗ[𝕜] 𝓗).domRestrict
    (LinearMap.ker (A : X →ₗ[𝕜] 𝓗))) (hj.comp Subtype.val_injective) _).1 hxd
  obtain ⟨h1, h2⟩ := crossingOperator_apply (B := T' t) hj (v := v) hv
  have h3 : (kernel j A).starProjection (T' t v) = 0 := by
    rw [← h2]
    exact hx0.trans (by simp)
  have hv0 : v = 0 := hε t ht v ((hker v).1 hv) fun w hw => by
    have h4 : j w ∈ kernel j A := ⟨w, (hker w).2 hw, rfl⟩
    have h5 := Submodule.inner_left_of_mem_orthogonal h4
      ((kernel j A).starProjection_apply_eq_zero_iff.1 h3)
    exact (hre _ _).trans ((congrArg _ h5).trans (map_zero _))
  subst hv0
  exact map_zero j

end Real

section Definition

variable [CompleteSpace X] [NormedSpace ℝ 𝓗] [IsScalarTower ℝ 𝕜 𝓗] {j : X →L[𝕜] 𝓗}

variable (𝕜 𝓗) in
/-- The real inner product space underlying an inner product space over `𝕜`. -/
abbrev realInnerProductSpace : InnerProductSpace ℝ 𝓗 where
  inner x y := RCLike.re ⟪x, y⟫_𝕜
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x
  conj_inner_symm x y := inner_re_symm _ _
  add_left x y z := by rw [inner_add_left, map_add]
  smul_left x y r := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul]
    rfl

variable {T T' : ℝ → X →L[𝕜] 𝓗} {a b : ℝ}

/-- A self-adjoint operator with compactly included domain is invertible after every small positive
shift. -/
theorem exists_forall_bijective {S : X →L[𝕜] 𝓗} (hc : IsCompactOperator j)
    (hj : Function.Injective j) (hS : IsSelfAdjoint (ofDomain j S)) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Ioc 0 δ, Function.Bijective (S + ε • j) := by
  let _ : InnerProductSpace ℝ 𝓗 := realInnerProductSpace 𝕜 𝓗
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  have h := compactResolvent_restrictScalars (fun _ _ => rfl) hc hj hS
  have hfin := (h.finite_eigenvalues (-1) 0).subset (sdiff_subset (t := {0}))
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, Function.Injective (S + ε • j) := by
    have h1 : ∀ᶠ μ : ℝ in 𝓝 0, μ ∉ _ := hfin.isClosed.isOpen_compl.mem_nhds fun h0 => h0.2 rfl
    have h2 : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually h1, Ioc_mem_nhdsGT one_pos] with ε hε hε1
    by_contra hn
    refine hε ⟨⟨⟨neg_le_neg hε1.2, neg_nonpos.2 hε1.1.le⟩, ?_⟩, (neg_neg_of_pos hε1.1).ne⟩
    rw [neg_smul, sub_neg_eq_add]
    exact hn
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have h3 := h.bijective_of_injective (c := -ε)
  rw [neg_smul, sub_neg_eq_add] at h3
  exact h3 (hsub hε)

/-- **Almost every shift of a path is transversal.** -/
theorem ae_isTransversal (hc : IsCompactOperator j) (hj : Function.Injective j)
    (hT : ∀ t ∈ Icc a b, HasDerivWithinAt T (T' t) (Icc a b) t)
    (hsa : ∀ t ∈ Icc a b, IsSelfAdjoint (ofDomain j (T t))) :
    ∀ᵐ ε : ℝ, IsTransversal j (fun t => T t + ε • j) T' a b := by
  let _ : InnerProductSpace ℝ 𝓗 := realInnerProductSpace 𝕜 𝓗
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  exact ae_isTransversal_aux (fun _ _ => rfl) hc hj hT hsa

/-- **The definition of the spectral flow by crossing operators.**  Let `T a + δ` and `T b + δ` be
injective for `0 < δ ≤ ε`, and let the path `T + ε` be transversal.  It has finitely many crossings,
and the sum of the signatures of its crossing operators is the spectral flow of `T`. -/
theorem isSpectralFlow_iff_eq_finsum_signature (hc : IsCompactOperator j)
    (hj : Function.Injective j) (hab : a < b)
    (hT : ∀ t ∈ Icc a b, HasDerivWithinAt T (T' t) (Icc a b) t)
    (hsa : ∀ t ∈ Icc a b, IsSelfAdjoint (ofDomain j (T t))) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ δ ∈ Ioc 0 ε, Function.Injective (T a + δ • j))
    (hb : ∀ δ ∈ Ioc 0 ε, Function.Injective (T b + δ • j))
    (htr : IsTransversal j (fun t => T t + ε • j) T' a b) :
    {t | t ∈ Icc a b ∧ ¬ Function.Injective (T t + ε • j)}.Finite ∧
      ∀ n, IsSpectralFlow (fun t => ofDomain j (T t)) a b n ↔
        n = ∑ᶠ t ∈ Ioo a b, signature (crossingOperator j (T t + ε • j) (T' t)) := by
  let _ : InnerProductSpace ℝ 𝓗 := realInnerProductSpace 𝕜 𝓗
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  obtain ⟨h1, h2⟩ := isSpectralFlow_finsum_signature (fun _ _ => rfl) hc hj hab hT hsa hε ha hb htr
  exact ⟨h1, fun n => ⟨fun h => h.unique h2, fun h => h ▸ h2⟩⟩

end Definition

end Checks.CrossingSum
